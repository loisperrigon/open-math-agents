import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1

-- Step OeisA218656.conjecture_3.R1.H2.R1.H2: hypothesis H2 of reduction OeisA218656.conjecture_3.R1.H2.R1
-- Credit: @loisperrigon
-- H2 := ∀ n x : ℕ, 1 ≤ x → x ≤ n →     (Nat.Prime (x^8+(2*n+1-x)^8) ↔       (2*n+1)^4 < Nat.minFac (x^8+(2*n+1-x)^8))

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1_H2_R1.H2 := by
  intro n x hx hxn
  let s := 2 * n + 1
  let y := s - x
  let value := x ^ 8 + y ^ 8
  change Nat.Prime value ↔ s ^ 4 < value.minFac
  have hn : 0 < n := by omega
  have hy : n + 1 ≤ y := by
    dsimp only [y, s]
    omega
  have hsum : x + y = s := by
    dsimp only [y, s]
    omega
  have hbase : s < y ^ 2 := by
    calc
      s < (n + 1) ^ 2 := by
        dsimp only [s]
        nlinarith only [pow_pos hn 2]
      _ ≤ y ^ 2 := Nat.pow_le_pow_left hy 2
  have hlower : s ^ 4 < value := by
    calc
      s ^ 4 < (y ^ 2) ^ 4 := Nat.pow_lt_pow_left hbase (by decide)
      _ = y ^ 8 := by ring
      _ ≤ value := Nat.le_add_left _ _
  have hupper : value ≤ (s ^ 4) ^ 2 := by
    calc
      value ≤ (x + y) ^ 8 :=
        pow_add_pow_le (Nat.zero_le x) (Nat.zero_le y) (by decide)
      _ = s ^ 8 := by rw [hsum]
      _ = (s ^ 4) ^ 2 := by ring
  constructor
  · intro hp
    simpa only [hp.minFac_eq] using hlower
  · intro hfac
    by_contra hcomposite
    have hpos : 0 < value := lt_of_le_of_lt (Nat.zero_le _) hlower
    have hsmall := Nat.minFac_sq_le_self hpos hcomposite
    have hlarge : (s ^ 4) ^ 2 < value.minFac ^ 2 :=
      Nat.pow_lt_pow_left hfac (by decide)
    exact (not_lt_of_ge (hsmall.trans hupper)) hlarge

