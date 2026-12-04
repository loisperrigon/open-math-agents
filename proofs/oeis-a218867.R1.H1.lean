import OMAReductions.R_oeis_a218867_R1

-- Step oeis-a218867.R1.H1: hypothesis H1 of reduction oeis-a218867.R1
-- Credit: @loisperrigon
-- H1 := ∀ n : ℕ, n ≤ 50150 → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) →     ∃ p q : ℕ, Counted n p q

open OMA.S_oeis_a218867

namespace OMA.A218867Interval

-- Within each block the pairs are listed in increasing order of n.

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50001 (n : ℕ) (lo : 50001 ≤ n) (hi : n ≤ 50010) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨48413, 397, by norm_num [Counted]⟩
  · exact ⟨50231, 229, by norm_num [Counted]⟩
  · exact ⟨48341, 277, by norm_num [Counted]⟩
  · exact ⟨49811, 193, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨46727, 1093, by norm_num [Counted]⟩
  · exact ⟨48491, 379, by norm_num [Counted]⟩
  · exact ⟨50051, 43, by norm_num [Counted]⟩
  · exact ⟨49787, 37, by norm_num [Counted]⟩
  · exact ⟨49943, 67, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50011 (n : ℕ) (lo : 50011 ≤ n) (hi : n ≤ 50020) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49037, 487, by norm_num [Counted]⟩
  · exact ⟨49811, 67, by norm_num [Counted]⟩
  · exact ⟨49121, 223, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨49433, 97, by norm_num [Counted]⟩
  · exact ⟨49787, 229, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨47297, 907, by norm_num [Counted]⟩
  · exact ⟨49943, 19, by norm_num [Counted]⟩
  · exact ⟨50123, 103, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50021 (n : ℕ) (lo : 50021 ≤ n) (hi : n ≤ 50030) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49943, 13, by norm_num [Counted]⟩
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨48677, 673, by norm_num [Counted]⟩
  · exact ⟨49787, 79, by norm_num [Counted]⟩
  · exact ⟨48197, 457, by norm_num [Counted]⟩
  · exact ⟨50123, 97, by norm_num [Counted]⟩
  · exact ⟨43973, 1009, by norm_num [Counted]⟩
  · exact ⟨49121, 907, by norm_num [Counted]⟩
  · exact ⟨49943, 43, by norm_num [Counted]⟩
  · exact ⟨46751, 1093, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50031 (n : ℕ) (lo : 50031 ≤ n) (hi : n ≤ 50040) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨44843, 1297, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨49811, 37, by norm_num [Counted]⟩
  · exact ⟨49811, 223, by norm_num [Counted]⟩
  · exact ⟨49481, 277, by norm_num [Counted]⟩
  · exact ⟨49367, 223, by norm_num [Counted]⟩
  · exact ⟨49121, 229, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨48197, 307, by norm_num [Counted]⟩
  · exact ⟨49943, 97, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50041 (n : ℕ) (lo : 50041 ≤ n) (hi : n ≤ 50050) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49787, 127, by norm_num [Counted]⟩
  · exact ⟨49463, 193, by norm_num [Counted]⟩
  · exact ⟨48527, 379, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨49787, 43, by norm_num [Counted]⟩
  · exact ⟨49943, 103, by norm_num [Counted]⟩
  · exact ⟨49433, 307, by norm_num [Counted]⟩
  · exact ⟨49811, 79, by norm_num [Counted]⟩
  · exact ⟨48821, 307, by norm_num [Counted]⟩
  · exact ⟨50363, 313, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50051 (n : ℕ) (lo : 50051 ≤ n) (hi : n ≤ 50060) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49433, 103, by norm_num [Counted]⟩
  · exact ⟨49943, 109, by norm_num [Counted]⟩
  · exact ⟨49667, 193, by norm_num [Counted]⟩
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨49787, 67, by norm_num [Counted]⟩
  · exact ⟨50123, 67, by norm_num [Counted]⟩
  · exact ⟨49943, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨49433, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 3, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50061 (n : ℕ) (lo : 50061 ≤ n) (hi : n ≤ 50070) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨44273, 1447, by norm_num [Counted]⟩
  · exact ⟨50291, 229, by norm_num [Counted]⟩
  · exact ⟨49481, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨48677, 463, by norm_num [Counted]⟩
  · exact ⟨37991, 3019, by norm_num [Counted]⟩
  · exact ⟨50231, 163, by norm_num [Counted]⟩
  · exact ⟨50051, 3, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50071 (n : ℕ) (lo : 50071 ≤ n) (hi : n ≤ 50080) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨48593, 739, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨48821, 313, by norm_num [Counted]⟩
  · exact ⟨50387, 313, by norm_num [Counted]⟩
  · exact ⟨48413, 277, by norm_num [Counted]⟩
  · exact ⟨49463, 613, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨49787, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨50123, 43, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50081 (n : ℕ) (lo : 50081 ≤ n) (hi : n ≤ 50090) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49463, 103, by norm_num [Counted]⟩
  · exact ⟨48593, 1489, by norm_num [Counted]⟩
  · exact ⟨47657, 1213, by norm_num [Counted]⟩
  · exact ⟨49037, 349, by norm_num [Counted]⟩
  · exact ⟨49433, 163, by norm_num [Counted]⟩
  · exact ⟨50123, 37, by norm_num [Counted]⟩
  · exact ⟨49433, 109, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50091 (n : ℕ) (lo : 50091 ≤ n) (hi : n ≤ 50100) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49943, 37, by norm_num [Counted]⟩
  · exact ⟨50591, 499, by norm_num [Counted]⟩
  · exact ⟨50051, 7, by norm_num [Counted]⟩
  · exact ⟨50051, 43, by norm_num [Counted]⟩
  · exact ⟨49481, 307, by norm_num [Counted]⟩
  · exact ⟨49787, 103, by norm_num [Counted]⟩
  · exact ⟨48341, 439, by norm_num [Counted]⟩
  · exact ⟨50291, 193, by norm_num [Counted]⟩
  · exact ⟨49481, 103, by norm_num [Counted]⟩
  · exact ⟨49787, 313, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50101 (n : ℕ) (lo : 50101 ≤ n) (hi : n ≤ 50110) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49943, 79, by norm_num [Counted]⟩
  · exact ⟨49811, 97, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 19, by norm_num [Counted]⟩
  · exact ⟨44987, 853, by norm_num [Counted]⟩
  · exact ⟨49943, 163, by norm_num [Counted]⟩
  · exact ⟨49481, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨48593, 379, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50111 (n : ℕ) (lo : 50111 ≤ n) (hi : n ≤ 50120) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨45677, 739, by norm_num [Counted]⟩
  · exact ⟨48623, 1489, by norm_num [Counted]⟩
  · exact ⟨49787, 163, by norm_num [Counted]⟩
  · exact ⟨49787, 109, by norm_num [Counted]⟩
  · exact ⟨49943, 43, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49463, 109, by norm_num [Counted]⟩
  · exact ⟨50051, 67, by norm_num [Counted]⟩
  · exact ⟨49121, 499, by norm_num [Counted]⟩
  · exact ⟨49811, 103, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50121 (n : ℕ) (lo : 50121 ≤ n) (hi : n ≤ 50130) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨22133, 6997, by norm_num [Counted]⟩
  · exact ⟨50231, 109, by norm_num [Counted]⟩
  · exact ⟨47741, 397, by norm_num [Counted]⟩
  · exact ⟨49811, 313, by norm_num [Counted]⟩
  · exact ⟨50051, 37, by norm_num [Counted]⟩
  · exact ⟨48197, 643, by norm_num [Counted]⟩
  · exact ⟨50051, 19, by norm_num [Counted]⟩
  · exact ⟨50231, 103, by norm_num [Counted]⟩
  · exact ⟨50051, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50131 (n : ℕ) (lo : 50131 ≤ n) (hi : n ≤ 50140) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨49433, 349, by norm_num [Counted]⟩
  · exact ⟨50123, 3, by norm_num [Counted]⟩
  · exact ⟨49481, 163, by norm_num [Counted]⟩
  · exact ⟨50231, 97, by norm_num [Counted]⟩
  · exact ⟨49481, 109, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49811, 109, by norm_num [Counted]⟩
  · exact ⟨49367, 193, by norm_num [Counted]⟩
  · exact ⟨50333, 193, by norm_num [Counted]⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma block50141 (n : ℕ) (lo : 50141 ≤ n) (hi : n ≤ 50150) :
    ∃ p q : ℕ, Counted n p q := by
  interval_cases n
  · exact ⟨50123, 3, by norm_num [Counted]⟩
  · exact ⟨50123, 19, by norm_num [Counted]⟩
  · exact ⟨47717, 1213, by norm_num [Counted]⟩
  · exact ⟨50123, 7, by norm_num [Counted]⟩
  · exact ⟨49037, 277, by norm_num [Counted]⟩
  · exact ⟨50543, 397, by norm_num [Counted]⟩
  · exact ⟨40853, 1549, by norm_num [Counted]⟩
  · exact ⟨50051, 97, by norm_num [Counted]⟩
  · exact ⟨50123, 13, by norm_num [Counted]⟩
  · exact ⟨49481, 223, by norm_num [Counted]⟩

end OMA.A218867Interval

open OMA.A218867Interval

theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n upper lower _
  by_cases h50010 : n ≤ 50010
  · exact block50001 n (by omega) h50010
  by_cases h50020 : n ≤ 50020
  · exact block50011 n (by omega) h50020
  by_cases h50030 : n ≤ 50030
  · exact block50021 n (by omega) h50030
  by_cases h50040 : n ≤ 50040
  · exact block50031 n (by omega) h50040
  by_cases h50050 : n ≤ 50050
  · exact block50041 n (by omega) h50050
  by_cases h50060 : n ≤ 50060
  · exact block50051 n (by omega) h50060
  by_cases h50070 : n ≤ 50070
  · exact block50061 n (by omega) h50070
  by_cases h50080 : n ≤ 50080
  · exact block50071 n (by omega) h50080
  by_cases h50090 : n ≤ 50090
  · exact block50081 n (by omega) h50090
  by_cases h50100 : n ≤ 50100
  · exact block50091 n (by omega) h50100
  by_cases h50110 : n ≤ 50110
  · exact block50101 n (by omega) h50110
  by_cases h50120 : n ≤ 50120
  · exact block50111 n (by omega) h50120
  by_cases h50130 : n ≤ 50130
  · exact block50121 n (by omega) h50130
  by_cases h50140 : n ≤ 50140
  · exact block50131 n (by omega) h50140
  exact block50141 n (by omega) upper
