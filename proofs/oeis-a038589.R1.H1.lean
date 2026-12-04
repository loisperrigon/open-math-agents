import OMAReductions.R_oeis_a038589_R1

-- Step oeis-a038589.R1.H1, credited to @loisperrigon.

open scoped BigOperators

namespace HexagonalRowCount

lemma mem_outer_interval (x : ℤ) (s : ℝ) (hs : 0 ≤ s) :
    x ∈ Finset.Icc (-(⌊Real.sqrt s⌋₊ : ℤ)) (⌊Real.sqrt s⌋₊ : ℤ) ↔
      (x : ℝ) ^ 2 ≤ s := by
  have hneg : -(⌊Real.sqrt s⌋ : ℤ) ≤ x ↔ -x ≤ ⌊Real.sqrt s⌋ := by omega
  simp only [Finset.mem_Icc, Int.natCast_floor_eq_floor (Real.sqrt_nonneg s),
    hneg, Int.le_floor, Int.cast_neg, Real.sq_le hs]
  constructor <;> rintro ⟨hl, hu⟩ <;> exact ⟨by linarith only [hl], hu⟩

lemma mem_row_interval (x : ℝ) (y : ℤ) (d : ℝ) (hd : 0 ≤ d) :
    y ∈ Finset.Icc ⌈(-x - Real.sqrt d) / 2⌉ ⌊(Real.sqrt d - x) / 2⌋ ↔
      (2 * (y : ℝ) + x) ^ 2 ≤ d := by
  rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, Real.sq_le hd]
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]

end HexagonalRowCount

theorem OMA.solution : OMA.R_oeis_a038589_R1.H1 := by
  classical
  intro n
  let s : ℝ := 4 * (n : ℝ) / 3
  let d (x : ℤ) : ℝ := 4 * (n : ℝ) - 3 * (x : ℝ) ^ 2
  let xs := Finset.Icc (-(⌊Real.sqrt s⌋₊ : ℤ)) (⌊Real.sqrt s⌋₊ : ℤ)
  let lo (x : ℤ) : ℤ := ⌈(-(x : ℝ) - Real.sqrt (d x)) / 2⌉
  let hi (x : ℤ) : ℤ := ⌊(Real.sqrt (d x) - (x : ℝ)) / 2⌋
  let row (x : ℤ) : Finset (ℤ × ℤ) := ({x} : Finset ℤ).product (Finset.Icc (lo x) (hi x))
  have hs : 0 ≤ s := by
    dsimp [s]
    positivity
  have hmem (x y : ℤ) :
      x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ) ↔ x ∈ xs ∧ y ∈ Finset.Icc (lo x) (hi x) := by
    have hx : x ∈ xs ↔ (x : ℝ) ^ 2 ≤ s := HexagonalRowCount.mem_outer_interval x s hs
    have hy (hd : 0 ≤ d x) :
        y ∈ Finset.Icc (lo x) (hi x) ↔ (2 * (y : ℝ) + (x : ℝ)) ^ 2 ≤ d x :=
      HexagonalRowCount.mem_row_interval (x : ℝ) y (d x) hd
    constructor
    · intro h
      have hR : (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 ≤ (n : ℝ) := by
        exact_mod_cast h
      have hsq : (2 * (y : ℝ) + (x : ℝ)) ^ 2 ≤ d x := by
        dsimp only [d]
        nlinarith only [hR]
      have hd : 0 ≤ d x := (sq_nonneg _).trans hsq
      have hxs : (x : ℝ) ^ 2 ≤ s := by
        dsimp only [s]
        dsimp only [d] at hd
        linarith only [hd]
      exact ⟨hx.mpr hxs, (hy hd).mpr hsq⟩
    · rintro ⟨hxs, hys⟩
      have hbound := hx.mp hxs
      have hd : 0 ≤ d x := by
        dsimp only [d]
        dsimp only [s] at hbound
        linarith only [hbound]
      have hsq := (hy hd).mp hys
      dsimp only [d] at hsq
      have hR : (x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 ≤ (n : ℝ) := by
        nlinarith only [hsq]
      exact_mod_cast hR
  have hset :
      {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ (n : ℤ)} =
        (↑(xs.biUnion row) : Set (ℤ × ℤ)) := by
    ext ⟨x, y⟩
    change (x ^ 2 + x * y + y ^ 2 ≤ (n : ℤ)) ↔ (x, y) ∈ xs.biUnion row
    rw [hmem x y]
    constructor
    · rintro ⟨hx, hy⟩
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_product.mpr ⟨by simp, hy⟩⟩
    · intro h
      obtain ⟨u, hu, hp⟩ := Finset.mem_biUnion.mp h
      have hp' : x = u ∧ y ∈ Finset.Icc (lo u) (hi u) := by
        simpa only [row, Finset.mem_product, Finset.mem_singleton] using hp
      obtain ⟨rfl, hy⟩ := hp'
      exact ⟨hu, hy⟩
  have hdisj : (↑xs : Set ℤ).PairwiseDisjoint row := by
    intro x hx z hz hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hpx : p.1 = x := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hpz : p.1 = z := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    exact hne (hpx.symm.trans hpz)
  have hcard : OMA.S_oeis_a038589.a n = ∑ x ∈ xs, (hi x - lo x + 1).toNat := by
    unfold OMA.S_oeis_a038589.a
    rw [hset, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro x hx
    have heq : hi x + 1 - lo x = hi x - lo x + 1 := by omega
    simp only [row, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc, heq]
  change (OMA.S_oeis_a038589.a n : ℝ) = ∑ x ∈ xs, ((hi x - lo x + 1).toNat : ℝ)
  rw [hcard, Nat.cast_sum]
