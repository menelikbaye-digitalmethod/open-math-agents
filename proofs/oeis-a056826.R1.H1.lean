import OMAReductions.R_oeis_a056826_R1

open OMA.S_oeis_a056826

-- Pocklington verifier adapted from the upstream OeisA38771 step.
open Finset

private def pm (k b e m : ℕ) : ℕ :=
  match k with
  | 0 => 1 % m
  | d+1 =>
    let r := pm d b (e/256) m
    (r^256 % m * (b^(e%256) % m)) % m

private theorem pm_eq (k : ℕ) (b e m : ℕ) (he : e < 256^k) :
    pm k b e m = b^e % m := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [pm]
  | succ k ih =>
    have hdiv : e / 256 < 256^k := by rw [pow_succ] at he; omega
    rw [pm,ih _ hdiv,← Nat.pow_mod,Nat.mod_mul_mod,Nat.mul_mod_mod,← pow_mul,← pow_add]
    rw [show e / 256 * 256 + e % 256 = e by omega]

-- Pocklington's criterion

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  set F := fprod fs with hFdef
  by_contra hN
  have hN1 : N ≠ 1 := by omega
  set p := N.minFac
  have hp : p.Prime := Nat.minFac_prime hN1
  have := Fact.mk hp
  have hpN : p ∣ N := Nat.minFac_dvd N
  have hsq2 : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hsq; simp at hsq; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  have hFp : F ∣ p - 1 := hord ▸ orderOf_dvd_of_pow_eq_one hfer
  have hFle : F + 1 ≤ p := by
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hFp
    omega
  have : (F + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

-- The kernel-checkable form

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (256 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

private theorem apEmpty : AllPrime [] := by simp [AllPrime]
private theorem apCons {q e : ℕ} {fs : List (ℕ × ℕ)} (hq : q.Prime) (ht : AllPrime fs) :
    AllPrime ((q,e)::fs) := ⟨hq,ht⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc23629 : Nat.Prime 23629 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc12995951 : Nat.Prime 12995951 :=
  pock_of 12995951 550 2 3 [(23629,1)] (apCons pc23629 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc45928080712531 : Nat.Prime 45928080712531 :=
  pock_of 45928080712531 3534030 2 6 [(12995951,1)] (apCons pc12995951 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1138924545509343739 : Nat.Prime 1138924545509343739 :=
  pock_of 1138924545509343739 24798 2 8 [(45928080712531,1)] (apCons pc45928080712531 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc26698669195830035929639 : Nat.Prime 26698669195830035929639 :=
  pock_of 26698669195830035929639 23442 2 10 [(1138924545509343739,1)] (apCons pc1138924545509343739 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc346925561398998693363198745164754923736919 : Nat.Prime 346925561398998693363198745164754923736919 :=
  pock_of 346925561398998693363198745164754923736919 12994114382794168762 2 18 [(26698669195830035929639,1)] (apCons pc26698669195830035929639 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc5682640695715598597289195445798685650810733221 : Nat.Prime 5682640695715598597289195445798685650810733221 :=
  pock_of 5682640695715598597289195445798685650810733221 16380 2 19 [(346925561398998693363198745164754923736919,1)] (apCons pc346925561398998693363198745164754923736919 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc269 : Nat.Prime 269 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc23 : Nat.Prime 23 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc98993 : Nat.Prime 98993 :=
  pock_of 98993 16 2 3 [(269,1),(23,1)] (apCons pc269 (apCons pc23 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc201549749 : Nat.Prime 201549749 :=
  pock_of 201549749 2036 2 4 [(98993,1)] (apCons pc98993 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc11971 : Nat.Prime 11971 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc808571116422079597 : Nat.Prime 808571116422079597 :=
  pock_of 808571116422079597 335124 2 8 [(201549749,1),(11971,1)] (apCons pc201549749 (apCons pc11971 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc18515925534213339494282994637 : Nat.Prime 18515925534213339494282994637 :=
  pock_of 18515925534213339494282994637 22899563388 2 12 [(808571116422079597,1)] (apCons pc808571116422079597 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc26627 : Nat.Prime 26627 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc159763 : Nat.Prime 159763 :=
  pock_of 159763 6 2 3 [(26627,1)] (apCons pc26627 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1289 : Nat.Prime 1289 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc831975408281 : Nat.Prime 831975408281 :=
  pock_of 831975408281 4040 2 5 [(159763,1),(1289,1)] (apCons pc159763 (apCons pc1289 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc5590874743648321 : Nat.Prime 5590874743648321 :=
  pock_of 5590874743648321 6720 2 7 [(831975408281,1)] (apCons pc831975408281 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc6730563356028044964614717 : Nat.Prime 6730563356028044964614717 :=
  pock_of 6730563356028044964614717 1203847996 2 11 [(5590874743648321,1)] (apCons pc5590874743648321 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc46153 : Nat.Prime 46153 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc276919 : Nat.Prime 276919 :=
  pock_of 276919 6 2 3 [(46153,1)] (apCons pc46153 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc3391 : Nat.Prime 3391 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc892073200291369 : Nat.Prime 892073200291369 :=
  pock_of 892073200291369 949992 2 7 [(276919,1),(3391,1)] (apCons pc276919 (apCons pc3391 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc14346217726594562459197 : Nat.Prime 14346217726594562459197 :=
  pock_of 14346217726594562459197 16081884 2 10 [(892073200291369,1)] (apCons pc892073200291369 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc7207 : Nat.Prime 7207 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc418007 : Nat.Prime 418007 :=
  pock_of 418007 58 2 3 [(7207,1)] (apCons pc7207 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc2508043 : Nat.Prime 2508043 :=
  pock_of 2508043 6 2 3 [(418007,1)] (apCons pc418007 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc66869442467 : Nat.Prime 66869442467 :=
  pock_of 66869442467 26662 2 5 [(2508043,1)] (apCons pc2508043 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc2024041062784512851 : Nat.Prime 2024041062784512851 :=
  pock_of 2024041062784512851 30268550 2 8 [(66869442467,1)] (apCons pc66869442467 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1223 : Nat.Prime 1223 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc37 : Nat.Prime 37 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1900543 : Nat.Prime 1900543 :=
  pock_of 1900543 42 2 3 [(1223,1),(37,1)] (apCons pc1223 (apCons pc37 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc2011 : Nat.Prime 2011 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc281420912955937 : Nat.Prime 281420912955937 :=
  pock_of 281420912955937 73632 2 6 [(1900543,1),(2011,1)] (apCons pc1900543 (apCons pc2011 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1097 : Nat.Prime 1097 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc521 : Nat.Prime 521 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc17146111 : Nat.Prime 17146111 :=
  pock_of 17146111 30 2 4 [(1097,1),(521,1)] (apCons pc1097 (apCons pc521 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1924513790863 : Nat.Prime 1924513790863 :=
  pock_of 1924513790863 112242 2 6 [(17146111,1)] (apCons pc17146111 (apEmpty)) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc9817 : Nat.Prime 9817 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc263 : Nat.Prime 263 :=
  by norm_num

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc1402653058171 : Nat.Prime 1402653058171 :=
  pock_of 1402653058171 543270 2 6 [(9817,1),(263,1)] (apCons pc9817 (apCons pc263 (apEmpty))) (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
private theorem pc3610674520568329405459071335304556918624821560331986013888631685758611388122113301633101835921047025427043478640629387386415503713486773922388609062634694203854853166695692495595837056285464730809495964484508839337484703281179717890621735258296719450661702077441654855948085900910899941664480583529973080757464941119429914486420618493798744201 : Nat.Prime 3610674520568329405459071335304556918624821560331986013888631685758611388122113301633101835921047025427043478640629387386415503713486773922388609062634694203854853166695692495595837056285464730809495964484508839337484703281179717890621735258296719450661702077441654855948085900910899941664480583529973080757464941119429914486420618493798744201 :=
  pock_of 3610674520568329405459071335304556918624821560331986013888631685758611388122113301633101835921047025427043478640629387386415503713486773922388609062634694203854853166695692495595837056285464730809495964484508839337484703281179717890621735258296719450661702077441654855948085900910899941664480583529973080757464941119429914486420618493798744201 231130312862172381474688062898030434765419161177026864280559022232003741236182674474160760597759424089413465796972583010785745497777152977085529818274293137428985400 2 143 [(5682640695715598597289195445798685650810733221,1),(18515925534213339494282994637,1),(6730563356028044964614717,1),(14346217726594562459197,1),(2024041062784512851,1),(281420912955937,1),(1924513790863,1),(1402653058171,1)] (apCons pc5682640695715598597289195445798685650810733221 (apCons pc18515925534213339494282994637 (apCons pc6730563356028044964614717 (apCons pc14346217726594562459197 (apCons pc2024041062784512851 (apCons pc281420912955937 (apCons pc1924513790863 (apCons pc1402653058171 (apEmpty))))))))) (by decide +kernel)

theorem OMA.solution : OMA.R_oeis_a056826_R1.H1 := pc3610674520568329405459071335304556918624821560331986013888631685758611388122113301633101835921047025427043478640629387386415503713486773922388609062634694203854853166695692495595837056285464730809495964484508839337484703281179717890621735258296719450661702077441654855948085900910899941664480583529973080757464941119429914486420618493798744201
