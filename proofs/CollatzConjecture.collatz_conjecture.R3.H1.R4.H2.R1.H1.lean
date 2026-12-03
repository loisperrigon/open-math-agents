import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1

open Finset CollatzConjecture

namespace OMA.CollatzOddMass

lemma halving_bound (s : Finset ℕ) (closed : ∀ n ∈ s, Even n → n / 2 ∈ s) :
    (∑ n ∈ s, (1 : ℚ) / n) ≤
      2 * ∑ n ∈ s.filter (fun n => ¬ Even n), (1 : ℚ) / n := by
  classical
  let evens := s.filter (fun n => Even n)
  have heven (n : ℕ) (hn : n ∈ evens) : Even n := (mem_filter.mp hn).2
  have hinj : Set.InjOn (fun n : ℕ => n / 2) (↑evens : Set ℕ) := by
    intro x hx y hy hxy
    change x / 2 = y / 2 at hxy
    obtain ⟨a, ha⟩ := heven x hx
    obtain ⟨b, hb⟩ := heven y hy
    omega
  have himage : evens.image (fun n => n / 2) ⊆ s := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    exact closed n (mem_filter.mp hn).1 (heven n hn)
  have hmass : 2 * (∑ n ∈ evens, (1 : ℚ) / n) ≤ ∑ n ∈ s, (1 : ℚ) / n := calc
    _ = ∑ n ∈ evens, (1 : ℚ) / (↑(n / 2) : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨a, ha⟩ := heven n hn
      have hhalf : n / 2 = a := by omega
      have htwice : n = 2 * a := by omega
      rw [hhalf, htwice]
      push_cast
      by_cases hz : (a : ℚ) = 0
      · simp [hz]
      · field_simp [hz] <;> ring
    _ = ∑ n ∈ evens.image (fun n => n / 2), (1 : ℚ) / n :=
      (Finset.sum_image (f := fun m : ℕ => (1 : ℚ) / m) hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg himage (by intros; positivity)
  have hsplit := Finset.sum_filter_add_sum_filter_not s (fun n => Even n)
    (fun n => (1 : ℚ) / n)
  dsimp only [evens] at hmass
  linarith only [hmass, hsplit]

lemma harmonic_block (N : ℕ) (hN : 0 < N) :
    (1 : ℚ) / 2 ≤ ∑ j ∈ range N, (1 : ℚ) / ((↑(N + j) : ℚ) + 1) := by
  have hpos : (0 : ℚ) < N := by exact_mod_cast hN
  calc
    (1 : ℚ) / 2 = ∑ _j ∈ range N, (1 : ℚ) / (2 * (N : ℚ)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [ne_of_gt hpos] <;> ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      apply one_div_le_one_div_of_le (by positivity)
      have hj' := mem_range.mp hj
      have hbound : N + j + 1 ≤ 2 * N := by omega
      exact_mod_cast hbound

lemma harmonic_dyadic (k : ℕ) :
    1 + (k : ℚ) / 2 ≤ ∑ n ∈ range (2 ^ k), (1 : ℚ) / ((n : ℚ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hblock := harmonic_block (2 ^ k) (by positivity)
    rw [Nat.cast_succ, pow_succ, Nat.mul_two, Finset.sum_range_add]
    linarith only [ih, hblock]

end OMA.CollatzOddMass

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1.H1 := by
  classical
  intro h d M hd
  obtain ⟨k, hkM, hk⟩ := h (4 * d) M (by omega)
  let s := @Finset.filter ℕ
    (fun n => 1 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
    (fun _ => Classical.propDecidable _) (range (2 ^ k))
  let o := @Finset.filter ℕ
    (fun n => Odd n ∧ 5 ≤ n ∧ ¬ ∃ t : ℕ, collatzStep^[t] n = 1)
    (fun _ => Classical.propDecidable _) (range (2 ^ k))
  have hscaled : ((4 * d : ℕ) : ℚ) * (∑ n ∈ o, (1 : ℚ) / n) ≤ (k : ℚ) := hk
  have hclosed : ∀ n ∈ s, Even n → n / 2 ∈ s := by
    intro n hn he
    obtain ⟨hr, hp, hbad⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (Nat.div_le_self n 2) (mem_range.mp hr)
    · obtain ⟨a, ha⟩ := he
      omega
    · rintro ⟨t, ht⟩
      apply hbad
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply, show collatzStep n = n / 2 by simp [collatzStep, he]]
      exact ht
  have hodd : s.filter (fun n => ¬ Even n) ⊆ o := by
    intro n hn
    obtain ⟨hs, hne⟩ := mem_filter.mp hn
    obtain ⟨hr, hp, hbad⟩ := mem_filter.mp hs
    have ho : Odd n := Nat.not_even_iff_odd.mp hne
    have hfive : 5 ≤ n := by
      by_contra! hsmall
      have hmod := Nat.odd_iff.mp ho
      have hcases : n = 1 ∨ n = 3 := by omega
      rcases hcases with rfl | rfl
      · exact hbad ⟨0, rfl⟩
      · exact hbad ⟨7, by decide⟩
    exact mem_filter.mpr ⟨hr, ho, hfive, hbad⟩
  have hoddSum : (∑ n ∈ s.filter (fun n => ¬ Even n), (1 : ℚ) / n) ≤
      ∑ n ∈ o, (1 : ℚ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hodd (by intros; positivity)
  have hbound : (∑ n ∈ s, (1 : ℚ) / n) ≤ 2 * ∑ n ∈ o, (1 : ℚ) / n :=
    (OMA.CollatzOddMass.halving_bound s hclosed).trans
      (mul_le_mul_of_nonneg_left hoddSum (by norm_num))
  have hprod := mul_le_mul_of_nonneg_left hbound (show (0 : ℚ) ≤ d by positivity)
  refine ⟨2 ^ k, hkM.trans (Nat.lt_two_pow_self (n := k)).le, ?_⟩
  change (d : ℚ) * (∑ n ∈ s, (1 : ℚ) / n) <
    ∑ n ∈ range (2 ^ k), (1 : ℚ) / ((n : ℚ) + 1)
  push_cast at hscaled
  nlinarith only [hprod, hscaled, OMA.CollatzOddMass.harmonic_dyadic k]
