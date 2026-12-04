import OMAReductions.R_Erdos19_erdos_19_variants_kahn_R1_H1_R1_H1_R1

-- Step Erdos19.erdos_19.variants.kahn.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction Erdos19.erdos_19.variants.kahn.R1.H1.R1.H1.R1
-- Credit: @loisperrigon
-- H1 := ∀ q : ℕ, 2 ≤ q → ∃ s : ℕ, 0 < s ∧ ∀ k : ℕ, 0 < k → ∃ D0 : ℕ,     ∀ n D m : ℕ, D0 ≤ D → ∀ H : Finset (Finset (Fin n)),       ∀ L : Finset (Fin n) → Finset (Fin m),         (∀ A ∈ H, ∀ B ∈ H, A ≠ B → (A ∩ B).card ≤ 1) →         (∀ A ∈ H, 2 ≤ A.card ∧ A.card ≤ 2 * q) →         (∀ i, (H.filter (fun A => i ∈ A)).card = D) →         (∀ A ∈ H, D + D / q ≤ (L A).card) →           ∃ K ⊆ H,             (∀ i, k * (K.filter (fun A => i ∈ A)).card ≤ D) ∧               ∀ i, k * ((H \ K).filter (fun A => i ∈ A)).card ≤ D

-- Counterexample and Lean argument from @brennanmceachran, desk note 973722.
open Finset

theorem OMA.disproof : ¬ (OMA.R_Erdos19_erdos_19_variants_kahn_R1_H1_R1_H1_R1.H1) := by
  classical
  intro h
  obtain ⟨_, _, hsplit⟩ := h 2 (by decide)
  obtain ⟨D0, hpartition⟩ := hsplit 3 (by decide)
  let D := D0 + 1
  let U := (univ : Finset (Fin (D + 1)))
  let H := U.powersetCard 2
  have size (A) (hA : A ∈ H) : A.card = 2 := (mem_powersetCard.mp hA).2
  have regular (i : Fin (D + 1)) : (H.filter (fun A => i ∈ A)).card = D := by
    have count := card_filter_powersetCard_subset ({i} : Finset _) U 2
      (by simp [U]) (by simp)
    simpa [H, U] using count
  have hlinear (A) (hA : A ∈ H) (B) (hB : B ∈ H) (hne : A ≠ B) :
      (A ∩ B).card ≤ 1 := by
    by_contra! hcard
    have leftEq : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left (by
      rw [size A hA]
      omega)
    have rightEq : A ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by
      rw [size B hB]
      omega)
    exact hne (leftEq.symm.trans rightEq)
  obtain ⟨K, hK, leftBound, rightBound⟩ := hpartition (D + 1) D (D + D / 2)
    (Nat.le_succ D0) H (fun _ => univ) hlinear
    (fun A hA => by rw [size A hA]; decide) regular (by simp)
  let i : Fin (D + 1) := 0
  have sub : K.filter (fun A => i ∈ A) ⊆ H.filter (fun A => i ∈ A) :=
    filter_subset_filter _ hK
  have diff : (H \ K).filter (fun A => i ∈ A) =
      H.filter (fun A => i ∈ A) \ K.filter (fun A => i ∈ A) := by
    ext A
    simp only [mem_filter, mem_sdiff]
    tauto
  have total := card_sdiff_add_card_eq_card sub
  rw [← diff, regular] at total
  have hleft := leftBound i
  have hright := rightBound i
  have hpos : 0 < D := Nat.zero_lt_succ D0
  omega

