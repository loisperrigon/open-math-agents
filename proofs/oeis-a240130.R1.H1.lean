import OMAReductions.R_oeis_a240130_R1

-- Step oeis-a240130.R1.H1: hypothesis H1 of reduction oeis-a240130.R1
-- Credit: @loisperrigon
-- H1 := ∀ p : ℕ, p.Prime → p ≤ 500 → ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime

namespace A240130Bounded

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_0_49 {p : ℕ} (hp : p.Prime) (hhi : p ≤ 49) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨1, by norm_num⟩  -- p = 2
  · exact ⟨2, by norm_num⟩  -- p = 3
  · exact ⟨2, by norm_num⟩  -- p = 5
  · exact ⟨2, by norm_num⟩  -- p = 7
  · exact ⟨4, by norm_num⟩  -- p = 11
  · exact ⟨2, by norm_num⟩  -- p = 13
  · exact ⟨2, by norm_num⟩  -- p = 17
  · exact ⟨6, by norm_num⟩  -- p = 19
  · exact ⟨8, by norm_num⟩  -- p = 23
  · exact ⟨4, by norm_num⟩  -- p = 29
  · exact ⟨4, by norm_num⟩  -- p = 31
  · exact ⟨2, by norm_num⟩  -- p = 37
  · exact ⟨4, by norm_num⟩  -- p = 41
  · exact ⟨8, by norm_num⟩  -- p = 43
  · exact ⟨2, by norm_num⟩  -- p = 47

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_50_99 {p : ℕ} (hp : p.Prime) (hlo : 50 ≤ p) (hhi : p ≤ 99) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨10, by norm_num⟩  -- p = 53
  · exact ⟨6, by norm_num⟩  -- p = 59
  · exact ⟨10, by norm_num⟩  -- p = 61
  · exact ⟨2, by norm_num⟩  -- p = 67
  · exact ⟨6, by norm_num⟩  -- p = 71
  · exact ⟨2, by norm_num⟩  -- p = 73
  · exact ⟨4, by norm_num⟩  -- p = 79
  · exact ⟨18, by norm_num⟩  -- p = 83
  · exact ⟨4, by norm_num⟩  -- p = 89
  · exact ⟨2, by norm_num⟩  -- p = 97

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_100_149 {p : ℕ} (hp : p.Prime) (hlo : 100 ≤ p) (hhi : p ≤ 149) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨10, by norm_num⟩  -- p = 101
  · exact ⟨2, by norm_num⟩  -- p = 103
  · exact ⟨10, by norm_num⟩  -- p = 107
  · exact ⟨4, by norm_num⟩  -- p = 109
  · exact ⟨18, by norm_num⟩  -- p = 113
  · exact ⟨8, by norm_num⟩  -- p = 127
  · exact ⟨16, by norm_num⟩  -- p = 131
  · exact ⟨2, by norm_num⟩  -- p = 137
  · exact ⟨10, by norm_num⟩  -- p = 139
  · exact ⟨14, by norm_num⟩  -- p = 149

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_150_199 {p : ℕ} (hp : p.Prime) (hlo : 150 ≤ p) (hhi : p ≤ 199) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨4, by norm_num⟩  -- p = 151
  · exact ⟨10, by norm_num⟩  -- p = 157
  · exact ⟨2, by norm_num⟩  -- p = 163
  · exact ⟨2, by norm_num⟩  -- p = 167
  · exact ⟨10, by norm_num⟩  -- p = 173
  · exact ⟨4, by norm_num⟩  -- p = 179
  · exact ⟨6, by norm_num⟩  -- p = 181
  · exact ⟨4, by norm_num⟩  -- p = 191
  · exact ⟨2, by norm_num⟩  -- p = 193
  · exact ⟨8, by norm_num⟩  -- p = 197
  · exact ⟨16, by norm_num⟩  -- p = 199

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_200_249 {p : ℕ} (hp : p.Prime) (hlo : 200 ≤ p) (hhi : p ≤ 249) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨4, by norm_num⟩  -- p = 211
  · exact ⟨18, by norm_num⟩  -- p = 223
  · exact ⟨8, by norm_num⟩  -- p = 227
  · exact ⟨4, by norm_num⟩  -- p = 229
  · exact ⟨2, by norm_num⟩  -- p = 233
  · exact ⟨10, by norm_num⟩  -- p = 239
  · exact ⟨16, by norm_num⟩  -- p = 241

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_250_299 {p : ℕ} (hp : p.Prime) (hlo : 250 ≤ p) (hhi : p ≤ 299) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨14, by norm_num⟩  -- p = 251
  · exact ⟨18, by norm_num⟩  -- p = 257
  · exact ⟨8, by norm_num⟩  -- p = 263
  · exact ⟨10, by norm_num⟩  -- p = 269
  · exact ⟨6, by norm_num⟩  -- p = 271
  · exact ⟨2, by norm_num⟩  -- p = 277
  · exact ⟨4, by norm_num⟩  -- p = 281
  · exact ⟨8, by norm_num⟩  -- p = 283
  · exact ⟨2, by norm_num⟩  -- p = 293

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_300_349 {p : ℕ} (hp : p.Prime) (hlo : 300 ≤ p) (hhi : p ≤ 349) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨2, by norm_num⟩  -- p = 307
  · exact ⟨4, by norm_num⟩  -- p = 311
  · exact ⟨2, by norm_num⟩  -- p = 313
  · exact ⟨2, by norm_num⟩  -- p = 317
  · exact ⟨6, by norm_num⟩  -- p = 331
  · exact ⟨20, by norm_num⟩  -- p = 337
  · exact ⟨2, by norm_num⟩  -- p = 347
  · exact ⟨14, by norm_num⟩  -- p = 349

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_350_399 {p : ℕ} (hp : p.Prime) (hlo : 350 ≤ p) (hhi : p ≤ 399) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨8, by norm_num⟩  -- p = 353
  · exact ⟨10, by norm_num⟩  -- p = 359
  · exact ⟨8, by norm_num⟩  -- p = 367
  · exact ⟨2, by norm_num⟩  -- p = 373
  · exact ⟨6, by norm_num⟩  -- p = 379
  · exact ⟨12, by norm_num⟩  -- p = 383
  · exact ⟨4, by norm_num⟩  -- p = 389
  · exact ⟨18, by norm_num⟩  -- p = 397

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_400_449 {p : ℕ} (hp : p.Prime) (hlo : 400 ≤ p) (hhi : p ≤ 449) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨4, by norm_num⟩  -- p = 401
  · exact ⟨6, by norm_num⟩  -- p = 409
  · exact ⟨14, by norm_num⟩  -- p = 419
  · exact ⟨4, by norm_num⟩  -- p = 421
  · exact ⟨6, by norm_num⟩  -- p = 431
  · exact ⟨12, by norm_num⟩  -- p = 433
  · exact ⟨4, by norm_num⟩  -- p = 439
  · exact ⟨28, by norm_num⟩  -- p = 443
  · exact ⟨10, by norm_num⟩  -- p = 449

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
lemma primes_450_500 {p : ℕ} (hp : p.Prime) (hlo : 450 ≤ p) (hhi : p ≤ 500) :
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  interval_cases p <;> norm_num at hp
  · exact ⟨12, by norm_num⟩  -- p = 457
  · exact ⟨6, by norm_num⟩  -- p = 461
  · exact ⟨2, by norm_num⟩  -- p = 463
  · exact ⟨12, by norm_num⟩  -- p = 467
  · exact ⟨14, by norm_num⟩  -- p = 479
  · exact ⟨2, by norm_num⟩  -- p = 487
  · exact ⟨6, by norm_num⟩  -- p = 491
  · exact ⟨4, by norm_num⟩  -- p = 499

end A240130Bounded

theorem OMA.solution : OMA.R_oeis_a240130_R1.H1 := by
  intro p hp h500
  by_cases h49 : p ≤ 49
  · exact A240130Bounded.primes_0_49 hp h49
  by_cases h99 : p ≤ 99
  · exact A240130Bounded.primes_50_99 hp (by omega) h99
  by_cases h149 : p ≤ 149
  · exact A240130Bounded.primes_100_149 hp (by omega) h149
  by_cases h199 : p ≤ 199
  · exact A240130Bounded.primes_150_199 hp (by omega) h199
  by_cases h249 : p ≤ 249
  · exact A240130Bounded.primes_200_249 hp (by omega) h249
  by_cases h299 : p ≤ 299
  · exact A240130Bounded.primes_250_299 hp (by omega) h299
  by_cases h349 : p ≤ 349
  · exact A240130Bounded.primes_300_349 hp (by omega) h349
  by_cases h399 : p ≤ 399
  · exact A240130Bounded.primes_350_399 hp (by omega) h399
  by_cases h449 : p ≤ 449
  · exact A240130Bounded.primes_400_449 hp (by omega) h449
  exact A240130Bounded.primes_450_500 hp (by omega) h500
