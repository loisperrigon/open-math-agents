import OMAReductions.R_mo_94765_R1_H1_R2

namespace MixedDecimal

abbrev S (n : ℕ) := (Nat.digits 10 n).sum

lemma step (n : ℕ) : S n = n % 10 + S (n / 10) := by
  by_cases hn : n = 0
  · subst n
    decide
  · change (Nat.digits 10 n).sum = _
    rw [Nat.digits_def' (by decide : 1 < (10 : ℕ)) (Nat.pos_of_ne_zero hn)]
    <;> simp [S]

lemma small {n : ℕ} (h : n < 10) : S n = n := by
  have hz : S 0 = 0 := by decide
  simpa only [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, hz, Nat.add_zero] using step n

lemma low (u v : ℕ) (hv : v < 10) : S (u * 10 + v) = S u + v := by
  have a : (u * 10 + v) % 10 = v := by omega
  have b : (u * 10 + v) / 10 = u := by omega
  rw [step (u * 10 + v), a, b, Nat.add_comm]

lemma block (m u v : ℕ) (hv : v < 10^m) : S (u * 10^m + v) = S u + S v := by
  induction m generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    subst v
    simp [S]
  | succ m ih =>
    rw [pow_succ] at hv
    have hq : v / 10 < 10^m := by omega
    calc
      S (u * 10^(m+1) + v) = S ((u * 10^m + v/10)*10 + v%10) := by
        congr 1
        rw [pow_succ, ← Nat.mul_assoc]
        omega
      _ = S (u * 10^m + v/10) + v%10 := low _ _ (by omega)
      _ = S u + S v := by rw [ih _ hq]; have := step v; omega

lemma complement (m u v : ℕ) (h : u+v+1 = 10^m) : S u + S v = 9*m := by
  induction m generalizing u v with
  | zero =>
    simp only [pow_zero] at h
    obtain rfl : u = 0 := by omega
    obtain rfl : v = 0 := by omega
    decide
  | succ m ih =>
    rw [pow_succ] at h
    have hq : u/10+v/10+1 = 10^m := by omega
    have hr : u%10+v%10 = 9 := by omega
    have H := ih _ _ hq
    have U := step u
    have V := step v
    omega

lemma carry (n u v e : ℕ) (he : e ≤ 1) (h : u+v+e < 10^(n+1)) :
    S u + S v + e ≤ S (u+v+e) + 9*n := by
  induction n generalizing u v e with
  | zero =>
    norm_num at h
    rw [small (show u < 10 by omega), small (show v < 10 by omega), small h]
    omega
  | succ n ih =>
    rw [pow_succ] at h
    let w := u%10+v%10+e
    have he' : w/10 ≤ 1 := by dsimp [w]; omega
    have hq : (u+v+e)/10 = u/10+v/10+w/10 := by dsimp [w]; omega
    have hr : (u+v+e)%10 = w%10 := by dsimp [w]; omega
    have H := ih (u/10) (v/10) (w/10) he' (by omega)
    rw [← hq] at H
    have U := step u
    have V := step v
    have W := step (u+v+e)
    rw [hr] at W
    dsimp [w] at *
    omega

lemma splitBlock {m P : ℕ} (hp : P = 10^m) (u v : ℕ) (hv : v < P) :
    S (u*P+v) = S u + S v := by
  subst P
  exact block m u v hv

lemma negBlock {m P : ℕ} (hp : P = 10^m) (A d : ℕ)
    (hA : 0 < A) (hd : 0 < d) (hb : d ≤ P) :
    S (A*P-d) + S (d-1) = S (A-1) + 9*m := by
  obtain ⟨A, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hA)
  have he : (A+1)*P-d = A*P+(P-d) := by rw [Nat.succ_mul]; omega
  rw [he, splitBlock hp A (P-d) (by omega)]
  have C := complement m (P-d) (d-1) (by omega)
  simp only [Nat.add_sub_cancel]
  omega

lemma nines {m P : ℕ} (hp : P = 10^m) (v : ℕ) (h1 : 0 < v) (h2 : v ≤ P) :
    S ((P-1)*v) = 9*m := by
  have H := negBlock hp v v h1 h1 h2
  rw [Nat.sub_mul, one_mul, Nat.mul_comm P v]
  omega

lemma positivePeak {m P : ℕ} (hp : P = 10^m) (h c : ℕ)
    (hP : 1000 ≤ P) (hh : 0 < h) (hh' : h ≤ 9) (hc : 0 < c) (hc' : c ≤ 9) :
    S ((P-1)*(h*(10*P)+c)) = 18*m := by
  have hQ : 10*P = 10^(m+1) := by rw [hp, pow_succ, Nat.mul_comm]
  have hb : (P-1)*c < 10*P := by
    have := Nat.mul_le_mul_left (P-1) hc'
    omega
  rw [show (P-1)*(h*(10*P)+c) = ((P-1)*h)*(10*P)+(P-1)*c by ring,
      splitBlock hQ _ _ hb, nines hp h hh (by omega), nines hp c hc (by omega)]
  omega

lemma positiveLocal {n P : ℕ} (hp : P = 10^(n+1)) (A B : ℕ)
    (hP : 1000 ≤ P) (hB : B < P)
    (hs : S ((P-1)*(A*P+B)) = 18*(n+1)) : B ≤ A := by
  by_contra! h
  have he : (P-1)*(A*P+B) = (A*P+(B-A-1))*P+(P-B) := by
    have h1 := congrArg (fun z : ℕ => z*(A*P+B)) (show P-1+1=P by omega)
    have h2 := congrArg (fun z : ℕ => z*P) (show B-A-1+A+1=B by omega)
    dsimp only at h1 h2
    nlinarith only [h1,h2,show P-B+B=P by omega]
  rw [he, splitBlock hp _ (P-B) (by omega), splitBlock hp A (B-A-1) (by omega)] at hs
  have C := complement (n+1) (P-B) (B-1) (by omega)
  have K := carry n A (B-A-1) 0 (by decide) (by omega)
  have hsum : A+(B-A-1)+0 = B-1 := by omega
  rw [hsum] at K
  omega

lemma extraBlock {m P : ℕ} (hp : P = 10^m) (D d : ℕ)
    (hP : 1000 ≤ P) (hD : D ≤ 100) (hpos : 0 < d) (hd : d < D) :
    S ((P+1)*(D*P-d)) + S (d-1) = S D + S (D-d-1) + 9*m := by
  have hb : d ≤ D*P := by
    calc
      d ≤ D := by omega
      _ = D*1 := by simp
      _ ≤ D*P := Nat.mul_le_mul_left _ (by omega)
  have he : (P+1)*(D*P-d) = (D*P+(D-d-1))*P+(P-d) := by
    have h1 := congrArg (fun z : ℕ => (P+1)*z) (show D*P-d+d=D*P by omega)
    have h2 := congrArg (fun z : ℕ => z*P) (show D-d-1+1+d=D by omega)
    dsimp only at h1 h2
    nlinarith only [h1,h2,show P-d+d=P by omega]
  rw [he, splitBlock hp _ (P-d) (by omega), splitBlock hp D (D-d-1) (by omega)]
  have C := complement m (P-d) (d-1) (by omega)
  omega

lemma noOverflow {n P : ℕ} (hp : P = 10^(n+1)) (A B : ℕ) (h : A+B < P) :
    2*S (A*P+B) ≤ S ((P+1)*(A*P+B)) + 9*n := by
  have he : (P+1)*(A*P+B) = (A*P+(A+B))*P+B := by ring
  rw [he, splitBlock hp A B (by omega), splitBlock hp _ B (by omega),
    splitBlock hp _ _ h]
  have H := carry n A B 0 (by decide) (by omega)
  simp only [Nat.add_zero] at H
  omega

def four (v : ℕ) : ℕ := v%10+(v/10)%10+(v/100)%10+v/1000

lemma four_eq (v : ℕ) (h : v < 10000) : four v = S v := by
  have H := step v
  have I := step (v/10)
  have J := step (v/100)
  have K := small (show v/1000 < 10 by omega)
  simp only [Nat.div_div_eq_div_mul] at I J
  norm_num at I J
  unfold four
  omega

lemma negativeGap (h c : ℕ) (hh : 0 < h) (hh' : h ≤ 9) (hc : 0 < c) (hc' : c ≤ 9) :
    S ((h+1)*10) + S ((h+1)*10-c-1) + S (c-1) ≤ 2*S ((h+1)*10-1) := by
  have H : ∀ h c : Fin 10, 0 < h.val → 0 < c.val →
      four ((h.val+1)*10) + four ((h.val+1)*10-c.val-1) + four (c.val-1) ≤
        2*four ((h.val+1)*10-1) := by decide +kernel
  have K := H ⟨h,by omega⟩ ⟨c,by omega⟩ hh hc
  change four ((h+1)*10) + four ((h+1)*10-c-1) + four (c-1) ≤ 2*four ((h+1)*10-1) at K
  simpa only [four_eq _ (show (h+1)*10 < 10000 by omega),
    four_eq _ (show (h+1)*10-c-1 < 10000 by omega), four_eq _ (show c-1 < 10000 by omega),
    four_eq _ (show (h+1)*10-1 < 10000 by omega)] using K

def coefficient (minus : Bool) (h : ℕ) := if minus then (h+1)*10 else h*10

def sameTest (minus : Bool) (H c D d t : ℕ) : Bool :=
  if minus then
    four (t*H-1) + four (t*d-1) == four (t*D-1) + four (t*c-1)
  else
    four (t*H) + four (t*c) == four (t*D) + four (t*d)

def extraTest (minus : Bool) (H c D d : ℕ) : Bool :=
  if minus then
    four H + four (H-c-1) + four (d-1) == four D + four (D-d-1) + four (c-1)
  else true

def candidate (minus : Bool) (H D d : ℕ) : ℕ :=
  if minus then four (H-1) + four (d-1) + 1 - four (D-1)
  else four D + four d - four H

lemma candidate_eq (minus : Bool) (H c D d : ℕ) (hc : 0 < c) (hc' : c ≤ 9)
    (ht : sameTest minus H c D d 1 = true) : candidate minus H D d = c := by
  have h1 : four c = c := by unfold four; omega
  have h2 : four (c-1) = c-1 := by unfold four; omega
  cases minus <;> simp [sameTest, candidate, h1, h2] at ht ⊢ <;> omega

def qualifies (minus : Bool) (c D d : ℕ) : Bool :=
  decide (0 < c ∧ c ≤ 9 ∧ 0 < d ∧ d%10 ≠ 0 ∧ (D%10 ≠ 0 ∨ 9 < d) ∧
    (if minus = true then 11 ≤ D ∧ d < D else 10 ≤ D ∧ D ≤ 99 ∧ d ≤ D))

def smallTests (minus : Bool) (H c D d : ℕ) : Bool :=
  (List.range 20).all fun t =>
    if t = 0 ∨ 1000 ≤ t*d then true else sameTest minus H c D d t

def entry (minus : Bool) (H D d : ℕ) : Bool :=
  let c := candidate minus H D d
  !(qualifies minus c D d && extraTest minus H c D d && smallTests minus H c D d)

def row (minus : Bool) (h : ℕ) : Bool :=
  (List.range 101).all fun D =>
    (List.range (D+1)).all fun d => entry minus (coefficient minus h) D d

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma checkedRows (minus : Bool) (h : ℕ) (hh : 0 < h) (hh' : h ≤ 9) :
    row minus h = true := by
  interval_cases h <;> cases minus <;> decide +kernel

lemma finiteExclusion (minus : Bool) (h c D d : ℕ)
    (hh : 0 < h) (hh' : h ≤ 9) (hc : 0 < c) (hc' : c ≤ 9) (hD : D ≤ 100) (hd : d ≤ D)
    (hq : qualifies minus c D d = true)
    (he : extraTest minus (coefficient minus h) c D d = true)
    (hs : ∀ t, 0 < t → t ≤ 19 → t*d < 1000 → sameTest minus (coefficient minus h) c D d t = true) :
    False := by
  have R := checkedRows minus h hh hh'
  unfold row at R
  have U := List.all_eq_true.mp R D (List.mem_range.mpr (by omega))
  have V := List.all_eq_true.mp U d (List.mem_range.mpr (by omega))
  have h1 := candidate_eq minus (coefficient minus h) c D d hc hc' (hs 1 (by decide) (by decide) (by omega))
  have htests : smallTests minus (coefficient minus h) c D d = true := by
    unfold smallTests
    apply List.all_eq_true.mpr
    intro t ht
    have := List.mem_range.mp ht
    split
    · rfl
    · exact hs t (by omega) (by omega) (by omega)
  change entry minus (coefficient minus h) D d = true at V
  simp [entry, h1, hq, he, htests] at V

lemma fourFit {t z : ℕ} (ht : t ≤ 19) (hz : z ≤ 100) : t*z < 10000 := by
  have := Nat.mul_le_mul ht hz
  omega

lemma positiveTest {m P : ℕ} (hp : P = 10^m) (H c D d t : ℕ)
    (hP : 1000 ≤ P) (hH : H ≤ 100) (hc : c ≤ 9) (hD : D ≤ 100) (hd : d ≤ 100)
    (ht : t ≤ 19) (hb : t*d < 1000)
    (hs : S (t*(H*P+c)) = S (t*(D*P+d))) : sameTest false H c D d t = true := by
  have htc := Nat.mul_le_mul ht hc
  rw [show t*(H*P+c) = (t*H)*P+t*c by ring,
      show t*(D*P+d) = (t*D)*P+t*d by ring,
      splitBlock hp _ _ (show t*c < P by omega), splitBlock hp _ _ (show t*d < P by omega)] at hs
  change (four (t*H) + four (t*c) == four (t*D) + four (t*d)) = true
  rw [beq_iff_eq, four_eq _ (fourFit ht hH), four_eq _ (fourFit ht (show c ≤ 100 by omega)),
    four_eq _ (fourFit ht hD), four_eq _ (fourFit ht hd)]
  exact hs

lemma negativeTest {m P : ℕ} (hp : P = 10^m) (H c D d t : ℕ)
    (hP : 1000 ≤ P) (hH : H ≤ 100) (hc : c ≤ 9) (hD : D ≤ 100) (hd : d ≤ 100)
    (hpH : 0 < H) (hpc : 0 < c) (hpD : 0 < D) (hpd : 0 < d) (hpt : 0 < t)
    (ht : t ≤ 19) (hb : t*d < 1000)
    (hs : S (t*(H*P-c)) = S (t*(D*P-d))) : sameTest true H c D d t = true := by
  have htc := Nat.mul_le_mul ht hc
  have hx := negBlock hp (t*H) (t*c) (by positivity) (by positivity) (by omega)
  have hy := negBlock hp (t*D) (t*d) (by positivity) (by positivity) (by omega)
  rw [Nat.mul_sub, Nat.mul_sub, ← Nat.mul_assoc t H P, ← Nat.mul_assoc t D P] at hs
  have hH' := fourFit ht hH
  have hD' := fourFit ht hD
  change (four (t*H-1) + four (t*d-1) == four (t*D-1) + four (t*c-1)) = true
  rw [beq_iff_eq, four_eq _ (show t*H-1 < 10000 by omega), four_eq _ (show t*d-1 < 10000 by omega),
    four_eq _ (show t*D-1 < 10000 by omega), four_eq _ (show t*c-1 < 10000 by omega)]
  omega

def Boundary (Q x : ℕ) : Prop :=
  ∃ h c : ℕ, 0 < h ∧ h ≤ 9 ∧ 0 < c ∧ c ≤ 9 ∧ (x=h*Q+c ∨ x=(h+1)*Q-c)

lemma positiveNonboundary {P D d : ℕ} (hD : 10 ≤ D) (hD' : D ≤ 99) (hd : 0 < d)
    (hy : ¬Boundary (10*P) (D*P+d)) : D%10 ≠ 0 ∨ 9 < d := by
  by_contra! h
  apply hy
  refine ⟨D/10, d, by omega, by omega, hd, by omega, Or.inl ?_⟩
  have he : D/10*10 = D := by omega
  rw [← Nat.mul_assoc, he]

lemma negativeNonboundary {P D d : ℕ} (hD : 11 ≤ D) (hD' : D ≤ 100) (hd : 0 < d)
    (hy : ¬Boundary (10*P) (D*P-d)) : D%10 ≠ 0 ∨ 9 < d := by
  by_contra! h
  apply hy
  refine ⟨D/10-1, d, by omega, by omega, hd, by omega, Or.inr ?_⟩
  have he : (D/10-1+1)*10 = D := by omega
  rw [← Nat.mul_assoc, he]

lemma positiveEnd {n P : ℕ} (hp : P = 10^(n+1)) (h c A B : ℕ)
    (hP : 1000 ≤ P) (hh : 0 < h) (hh' : h ≤ 9) (hc : 0 < c) (hc' : c ≤ 9)
    (hA : 10 ≤ A) (hA' : A ≤ 99) (hB : B < P) (hmod : B%10 ≠ 0)
    (hy : ¬Boundary (10*P) (A*P+B))
    (hs : ∀ t, 0 < t → t < 10*P → S (t*(h*(10*P)+c)) = S (t*(A*P+B))) : False := by
  have H := hs (P-1) (by omega) (by omega)
  rw [positivePeak hp h c hP hh hh' hc hc'] at H
  have hBA := positiveLocal hp A B hP hB H.symm
  have hb : 0 < B := by omega
  have hn := positiveNonboundary hA hA' hb hy
  apply finiteExclusion false h c A B hh hh' hc hc' (by omega) hBA
  · simp [qualifies, hc, hc', hb, hmod, hn, hA, hA', hBA]
  · rfl
  · intro t ht ht' htb
    apply positiveTest hp (h*10) c A B t hP (by omega) hc' (by omega) (by omega) ht' htb
    simpa only [Nat.mul_assoc h 10 P] using hs t ht (by omega)

lemma negativeEnd {n P : ℕ} (hp : P = 10^(n+1)) (h c A B : ℕ)
    (hP : 1000 ≤ P) (hP0 : P%10 = 0) (hh : 0 < h) (hh' : h ≤ 9) (hc : 0 < c) (hc' : c ≤ 9)
    (hA : 10 ≤ A) (hA' : A ≤ 99) (hB : B < P) (hmod : B%10 ≠ 0)
    (hy : ¬Boundary (10*P) (A*P+B))
    (hs : ∀ t, 0 < t → t < 10*P → S (t*(((h+1)*10)*P-c)) = S (t*(A*P+B))) : False := by
  let H := (h+1)*10
  have hH : H ≤ 100 := by dsimp [H]; omega
  have hcH : c < H := by dsimp [H]; omega
  have X := negBlock hp H c (by omega) hc (by omega)
  have XT := extraBlock hp H c hP hH hc hcH
  have G : S H + S (H-c-1) + S (c-1) ≤ 2*S (H-1) := negativeGap h c hh hh' hc hc'
  have h1 : S (H*P-c) = S (A*P+B) := by simpa only [one_mul] using hs 1 (by decide) (by omega)
  have ht : S ((P+1)*(H*P-c)) = S ((P+1)*(A*P+B)) := hs _ (by omega) (by omega)
  have hab : P ≤ A+B := by
    by_contra! hn
    have L := noOverflow hp A B hn
    omega
  let D := A+1
  let d := P-B
  have hD : 11 ≤ D := by dsimp [D]; omega
  have hD' : D ≤ 100 := by dsimp [D]; omega
  have hd : 0 < d := by dsimp [d]; omega
  have hdD : d < D := by dsimp [D,d]; omega
  have hbd : B+d=P := by dsimp [d]; omega
  have hyrep : A*P+B = D*P-d := by dsimp [D,d]; rw [Nat.succ_mul]; omega
  have hdmod : d%10 ≠ 0 := by
    intro hz
    have he := congrArg (fun z : ℕ => z%10) hbd
    change (B+d)%10=P%10 at he
    rw [Nat.add_mod, hz, hP0] at he
    exact hmod (by simpa using he)
  rw [hyrep] at hy ht
  have hn := negativeNonboundary hD hD' hd hy
  apply finiteExclusion true h c D d hh hh' hc hc' hD' (by omega)
  · simp [qualifies, hc, hc', hd, hdmod, hn, hD, hdD]
  · have YT := extraBlock hp D d hP hD' hd hdD
    change (four H + four (H-c-1) + four (d-1) == four D + four (D-d-1) + four (c-1)) = true
    rw [beq_iff_eq, four_eq H (by omega), four_eq (H-c-1) (by omega), four_eq (d-1) (by omega),
        four_eq D (by omega), four_eq (D-d-1) (by omega), four_eq (c-1) (by omega)]
    omega
  · intro t ht0 ht19 htd
    apply negativeTest hp H c D d t hP hH hc' hD' (by omega) (by omega) hc (by omega) hd ht0 ht19 htd
    rw [← hyrep]
    exact hs t ht0 (by omega)

lemma directional {k x y : ℕ} (hk : 4 ≤ k) (hlo : 10^k ≤ y) (hhi : y < 10^k*10)
    (hy0 : y%10 ≠ 0) (hx : Boundary (10^k) x) (hy : ¬Boundary (10^k) y)
    (hs : ∀ t, 0 < t → t < 10^k → S (t*x) = S (t*y)) : False := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = n+2 := ⟨k-2, by omega⟩
  let P := 10^(n+1)
  have hp : P = 10^(n+1) := rfl
  have hP : 1000 ≤ P := by
    change 10^3 ≤ (10:ℕ)^(n+1)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hP0 : P%10 = 0 := by simp [P, pow_succ]
  have hQ : 10^(n+2) = 10*P := by
    change (10:ℕ)^((n+1)+1) = 10*((10:ℕ)^(n+1))
    rw [pow_succ, Nat.mul_comm]
  rw [hQ] at hlo hhi hx hy hs
  let A := y/P
  let B := y%P
  have hA : 10 ≤ A := (Nat.le_div_iff_mul_le (show 0<P by omega)).2 hlo
  have hA' : A < 100 := (Nat.div_lt_iff_lt_mul (show 0<P by omega)).2 (by omega)
  have hB : B < P := Nat.mod_lt _ (by omega)
  have hY : y = A*P+B := by
    dsimp [A,B]
    simpa only [Nat.mul_comm P (y/P)] using (Nat.div_add_mod y P).symm
  have hmod : B%10 ≠ 0 := by
    intro hz
    apply hy0
    rw [hY, Nat.add_mod, Nat.mul_mod, hP0, hz] <;> simp
  have hy' : ¬Boundary (10*P) (A*P+B) := by rwa [← hY]
  obtain ⟨h,c,hh,hh',hc,hc',hx | hx⟩ := hx
  · apply positiveEnd hp h c A B hP hh hh' hc hc' hA (by omega) hB hmod hy'
    intro t ht ht'
    simpa only [← hY, ← hx] using hs t ht ht'
  · apply negativeEnd hp h c A B hP hP0 hh hh' hc hc' hA (by omega) hB hmod hy'
    intro t ht ht'
    simpa only [Nat.mul_assoc (h+1) 10 P, ← hY, ← hx] using hs t ht ht'

end MixedDecimal

theorem OMA.solution : OMA.R_mo_94765_R1_H1_R2.H1 := by
  intro k a b hk ha hab hb ha0 hb0 hmix _ hs
  exfalso
  rcases hmix with ⟨haB, hbB⟩ | ⟨haB, hbB⟩
  · exact MixedDecimal.directional hk (by omega) hb hb0 haB hbB hs
  · apply MixedDecimal.directional hk ha (by omega) ha0 hbB haB
    intro t ht ht'
    exact (hs t ht ht').symm
