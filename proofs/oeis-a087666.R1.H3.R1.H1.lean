import OMAReductions.R_oeis_a087666_R1_H3_R1

-- Step oeis-a087666.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a087666.R1.H3.R1
-- Credit: @loisperrigon
-- H1 := (∃ C : ℕ, ∀ n : ℕ, 6 ≤ n →     ((∑ m ∈ Finset.Icc 6 n, (a m : ℤ)) - 2 * (n : ℤ)) ^ 2 ≤ (C : ℤ) * (n : ℤ)) →   (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 6 ≤ n →     |(∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)| ≤ C * Real.sqrt (n : ℝ))

open OMA.S_oeis_a087666

theorem OMA.solution : OMA.R_oeis_a087666_R1_H3_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt (C : ℝ) + 1, by positivity, ?_⟩
  intro n hn
  have hsq : ((∑ m ∈ Finset.Icc 6 n, (a m : ℝ)) - 2 * (n : ℝ)) ^ 2 ≤
      (C : ℝ) * (n : ℝ) := by
    simpa using (Int.cast_le (R := ℝ)).2 (hC n hn)
  have hbound := Real.abs_le_sqrt hsq
  rw [Real.sqrt_mul (Nat.cast_nonneg C)] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _))

