import OMAReductions.R_oeis_a117339_R2_H2_R1

/-!
# Smooth returns in A117339 under an arbitrary common multiplier

For any positive seed pair with an odd entry, write the seeds as k*a and k*b.
If the original total is 7-smooth and at least 64, the kernel certificate below
gives a 7-smooth return of at most half that total whenever a+b ≤ 128. There is
no bound on k. At a composite update the certificate divides either the base
sum or the multiplier by the largest prime factor. In the latter case it checks
every possible new largest prime, including the separate case of multiplier one.

Independently, if k has at least eighteen prime factors with multiplicity,
eighteen composite updates contract every positive pair sufficiently. This
argument needs no hypothesis on the initial sum. A residue-class height bound
gives a subsequent smooth return with sum at most 65 times the new maximum.

The remaining steps concern primitive ratios of sum above 128. H1 handles
coprime seeds. H2 waits for a sufficiently small smooth sum or a controlled
smooth return at which the entries are coprime.

Credit: @i-qedaudit. The smooth-return target is due to @strickvl, the shift
lemma and residue-weight entrance certificate to @RoaringRagnar, and the
even-seed rank proof to @lozeio. The latter
credits @thehalvo for the earlier identification of the limiting constant.
-/
namespace OMA.R_oeis_a117339_R2_H2_R1_H1_R2
open OMA.S_oeis_a117339 OMA.R_oeis_a117339_R2

private theorem largest_mem {n : ℕ} (hn : 1<n) :
    n.primeFactorsList.getLastD 1 ∈ n.primeFactorsList := by
  have he := (Nat.primeFactorsList_ne_nil n).mpr hn
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast he, Option.getD_some]
  exact List.getLast_mem _

private theorem largest_bound {n t : ℕ} (ht : t ∈ n.primeFactorsList) :
    t ≤ n.primeFactorsList.getLastD 1 := by
  have he := List.ne_nil_of_mem ht
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast he, Option.getD_some]
  exact (Nat.primeFactorsList_sorted n).pairwise.rel_getLast ht

private theorem largest_mul {k s : ℕ} (hk : 1<k) (hs : 1<s) :
    (k*s).primeFactorsList.getLastD 1 =
      max (k.primeFactorsList.getLastD 1) (s.primeFactorsList.getLastD 1) := by
  have hks : 1<k*s := by nlinarith
  have hm (t : ℕ) := @Nat.mem_primeFactorsList_mul k s (Nat.ne_zero_of_lt hk) (Nat.ne_zero_of_lt hs) t
  apply le_antisymm
  · rcases (hm _).mp (largest_mem hks) with h|h
    · exact (largest_bound h).trans (le_max_left _ _)
    · exact (largest_bound h).trans (le_max_right _ _)
  · apply max_le
    · exact largest_bound ((hm _).mpr (Or.inl (largest_mem hk)))
    · exact largest_bound ((hm _).mpr (Or.inr (largest_mem hs)))

private theorem prime_largest {p : ℕ} (hp : p.Prime) : p.primeFactorsList.getLastD 1 = p := by
  simp [Nat.primeFactorsList_prime hp]

/-- A factor table is certified by a prime bitmap and the strictly smaller
cofactor. Every flagged prime has an explicit bounded trial-division check. -/
private theorem certify_table (factor : ℕ → ℕ) (flags : ℕ)
    (fallback : ∀ n, 4736≤n → factor n = n.primeFactorsList.getLastD 1)
    (primes : ∀ i : Fin 74, ∀ j : Fin 64, let v := 64*i.val+j.val
      flags.testBit v = true → 2≤v ∧ ∀ d : Fin 69, 2≤d.val → d.val*d.val≤v → v%d.val≠0)
    (factors : ∀ i : Fin 74, ∀ j : Fin 64, let v := 64*i.val+j.val
      let p := factor v
      if v<2 then p=1 else 2≤p ∧ flags.testBit p = true ∧ p≤v ∧ v%p=0 ∧
        (p<v → factor (v/p)≤p)) (n : ℕ) : factor n = n.primeFactorsList.getLastD 1 := by
  let gp (v : ℕ) := v.primeFactorsList.getLastD 1
  change factor n = gp n
  have primeBit (v : ℕ) (hv : v<4736) (bit : flags.testBit v = true) : v.Prime := by
    have h := primes ⟨v/64, by omega⟩ ⟨v%64, Nat.mod_lt _ (by decide)⟩
    change flags.testBit (64*(v/64)+v%64) = true → _ at h
    rw [show 64*(v/64)+v%64=v by omega] at h
    obtain ⟨lo,trial⟩ := h bit
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨lo,?_⟩
    intro d hd hds divides
    have hsq : v.sqrt < 69 := Nat.sqrt_lt.mpr (by omega)
    exact trial ⟨d,by omega⟩ hd (Nat.le_sqrt.mp hds) (Nat.mod_eq_zero_of_dvd divides)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases cap : n<4736
    · have get := factors ⟨n/64,by omega⟩ ⟨n%64,Nat.mod_lt _ (by decide)⟩
      dsimp only at get
      rw [show 64*(n/64)+n%64=n by omega] at get
      by_cases small : n<2
      · rw [if_pos small] at get
        interval_cases n <;> simpa [gp] using get
      rw [if_neg small] at get
      obtain ⟨lo,bit,le,divides,rest⟩ := get
      have hp := primeBit (factor n) (by omega) bit
      by_cases eq : factor n=n
      · rw [eq] at hp
        change factor n = n.primeFactorsList.getLastD 1
        rw [prime_largest hp,eq]
      have lt : factor n<n := by omega
      have hd : factor n ∣ n := Nat.dvd_of_mod_eq_zero divides
      have mul := Nat.mul_div_cancel' hd
      have rbig : 1<n/factor n := by
        by_contra! hsmall
        have := Nat.mul_le_mul_left (factor n) hsmall
        simp only [Nat.mul_one] at this
        omega
      have rlt : n/factor n<n := Nat.div_lt_self (by omega) (by omega)
      calc
        factor n = max (gp (factor n)) (gp (n/factor n)) := by
          have fp : gp (factor n) = factor n := prime_largest hp
          rw [fp, ← ih _ rlt, max_eq_left (rest lt)]
        _ = gp (factor n*(n/factor n)) := (largest_mul (by omega) rbig).symm
        _ = gp n := congrArg gp mul
    · exact fallback n (by omega)

/- A certificate is sound for any functions that agree with the largest
prime factor and the recurrence update. Its recursion runs on five symbolic
updates. A branch where the multiplier becomes one can use 32 ordinary updates. -/
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1800000 in
private theorem checked_orbits (gp advance : ℕ → ℕ)
    (eqn : ∀ n, gp n = n.primeFactorsList.getLastD 1)
    (advance_eq : ∀ n, advance n = reduceSum n) (a b k : ℕ) (ha : 0<a) (hb : 0<b) (hk : 0<k)
    (ho : Odd (k*a) ∨ Odd (k*b)) (cap : a+b≤128)
    (sm : ∀ p ∈ (k*(a+b)).primeFactorsList, p≤7) (big : 64≤k*(a+b)) :
  let mark (x y w : ℕ) : Bool := 2*(x+y)≤w && gp (x+y)≤7
  let concrete (d : ℕ) : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) mark
      (fun _ prev x y w => mark x y w || prev y (advance (x+y)) w) d
  let scaled (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      (fun x y w _ => mark x y w) (fun _ prev x y w p => mark x y w ||
        let s := x+y
        let q := max p (gp s)
        if q ∣ s then prev y (s/q) w p
        else (p*w<64 || concrete 32 (p*y) s (p*w)) &&
          (p<3 || prev (p*y) s (p*w) 3) &&
          (p<5 || prev (p*y) s (p*w) 5) &&
          (p<7 || prev (p*y) s (p*w) 7)) d
  let sample (s x : ℕ) : Bool :=
    if 0<x ∧ x<s ∧ (x%2=1 ∨ (s-x)%2=1) then
      (s<64 || concrete 32 x (s-x) s) && scaled 5 x (s-x) s 3 &&
        scaled 5 x (s-x) s 5 && scaled 5 x (s-x) s 7
    else true
  (List.range 129).all (fun s =>
      if gp s ≤7 then (List.range s).all (sample s) else true) = true →
    ∃ i : ℕ, (∀ p ∈ (term (k*a) (k*b) i + term (k*a) (k*b) (i+1)).primeFactorsList, p≤7) ∧
      2*(term (k*a) (k*b) i + term (k*a) (k*b) (i+1)) ≤ k*(a+b) := by
  intro mark concrete scaled sample allRows
  have concrete_zero (a b w : ℕ) : concrete 0 a b w = mark a b w := rfl
  have concrete_succ (d a b w : ℕ) : concrete (d+1) a b w =
      (mark a b w || concrete d b (advance (a+b)) w) := rfl
  have scaled_zero (a b w p : ℕ) : scaled 0 a b w p = mark a b w := rfl
  have scaled_succ (d a b w p : ℕ) : scaled (d+1) a b w p = (mark a b w ||
      let s := a+b
      let q := max p (gp s)
      if q ∣ s then scaled d b (s/q) w p
      else (p*w<64 || concrete 32 (p*b) s (p*w)) &&
        (p<3 || scaled d (p*b) s (p*w) 3) &&
        (p<5 || scaled d (p*b) s (p*w) 5) &&
        (p<7 || scaled d (p*b) s (p*w) 7)) := rfl
  clear_value scaled concrete
  have gp_mem {n : ℕ} (hn : 1<n) : gp n ∈ n.primeFactorsList := by rw [eqn]; exact largest_mem hn
  have gp_bound {n t : ℕ} (ht : t ∈ n.primeFactorsList) : t ≤ gp n := by rw [eqn]; exact largest_bound ht
  have gp_mul {u v : ℕ} (hu : 1<u) (hv : 1<v) : gp (u*v) = max (gp u) (gp v) := by
    simp only [eqn]; exact largest_mul hu hv
  let Hit (x y w : ℕ) : Prop := ∃ i : ℕ,
    (∀ p ∈ (term x y i + term x y (i+1)).primeFactorsList, p ≤ 7) ∧
    2*(term x y i + term x y (i+1)) ≤ w
  have back (a b w : ℕ) (h : Hit b (reduceSum (a+b)) w) : Hit a b w := by
    change Hit (term a b 1) (term a b (1+1)) w at h
    obtain ⟨i,hi⟩ := h
    refine ⟨1+i,?_⟩
    simpa only [OMA.R_oeis_a117339_R2.shift, Nat.add_assoc] using hi


  have marked (a b w : ℕ) (h : mark a b w) : Hit a b w := by
    obtain ⟨hle,hsm⟩ : 2*(a+b)≤w ∧ gp (a+b)≤7 := by simpa [mark] using h
    exact ⟨0, fun _ hp => (gp_bound hp).trans hsm, hle⟩


  have concrete_sound (d a b w : ℕ) (h : concrete d a b w) : Hit a b w := by
    induction d generalizing a b with
    | zero => rw [concrete_zero] at h; exact marked _ _ _ h
    | succ d ih =>
      rw [concrete_succ] at h
      rcases Bool.or_eq_true_iff.mp h with hh|hh
      · exact marked _ _ _ hh
      · apply back a b w
        rw [← advance_eq (a+b)]
        exact ih _ _ hh


  have gp_cases {k : ℕ} (hk : 1<k) (ho : Odd k) (h7 : gp k ≤ 7) :
      gp k = 3 ∨ gp k = 5 ∨ gp k = 7 := by
    have hm := gp_mem hk
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hd := Nat.dvd_of_mem_primeFactorsList hm
    have h2 : gp k ≠ 2 := by
      intro he
      rw [he] at hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
    have lo := hp.two_le
    have n4 : gp k ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have n6 : gp k ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
    omega


  have marked_mul {k a b w : ℕ} (hk : 1<k) (hs : 1<a+b) (hk7 : gp k ≤ 7)
      (h : mark a b w) : Hit (k*a) (k*b) (k*w) := by
    obtain ⟨hle,hsm⟩ : 2*(a+b)≤w ∧ gp (a+b)≤7 := by simpa [mark] using h
    refine ⟨0,?_,?_⟩
    · change ∀ p ∈ (k*a+k*b).primeFactorsList, p ≤ 7
      rw [← Nat.mul_add]
      intro p hp
      exact (gp_bound hp).trans (by rw [gp_mul hk hs]; exact max_le hk7 hsm)
    · change 2*(k*a+k*b) ≤ k*w
      calc
        _ = k*(2*(a+b)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left k hle


  have scaled_sound (d a b w p k : ℕ) (ha : 0<a) (hb : 0<b)
      (hk : 1<k) (ho : Odd k) (hgp : gp k = p) (h7 : p≤7)
      (big : 64≤k*w) (pass : scaled d a b w p) : Hit (k*a) (k*b) (k*w) := by
    induction d generalizing a b w p k with
    | zero => rw [scaled_zero] at pass; exact marked_mul hk (by omega) (hgp ▸ h7) pass
    | succ d ih =>
      have hs : 1<a+b := by omega
      have hk7 : gp k ≤ 7 := hgp.trans_le h7
      rw [scaled_succ] at pass
      rcases Bool.or_eq_true_iff.mp pass with stop|step
      · exact marked_mul hk hs hk7 stop
      let s := a+b
      let q := max p (gp s)
      change (if q ∣ s then scaled d b (s/q) w p
        else (p*w<64 || concrete 32 (p*b) s (p*w)) &&
            (p<3 || scaled d (p*b) s (p*w) 3) &&
            (p<5 || scaled d (p*b) s (p*w) 5) &&
            (p<7 || scaled d (p*b) s (p*w) 7)) = true at step
      have hkmem : p ∈ k.primeFactorsList := hgp ▸ gp_mem hk
      have hp := Nat.prime_of_mem_primeFactorsList hkmem
      have hqpos : 0<q := hp.pos.trans_le (le_max_left _ _)
      have hdS : gp s ∣ s := Nat.dvd_of_mem_primeFactorsList (gp_mem hs)
      have red : reduceSum (k*a+k*b) = k*s/q := by
        rw [← Nat.mul_add]
        change (if (k*s).Prime then k*s else k*s/((k*s).primeFactorsList.getLastD 1)) = _
        rw [← eqn (k*s)]
        rw [if_neg (Nat.not_prime_mul (by omega) (by omega)), gp_mul hk hs, hgp]
      apply back
      rw [red]
      by_cases divides : q ∣ s
      · have sub : scaled d b (s/q) w p := by simpa only [if_pos divides] using step
        rw [Nat.mul_div_assoc _ divides]
        exact ih b (s/q) w p k hb (Nat.div_pos (Nat.le_of_dvd (by omega) divides) hqpos)
          hk ho hgp h7 big sub
      · have branch : ((p*w<64 || concrete 32 (p*b) s (p*w)) &&
            (p<3 || scaled d (p*b) s (p*w) 3) &&
            (p<5 || scaled d (p*b) s (p*w) 5) &&
            (p<7 || scaled d (p*b) s (p*w) 7)) := by
          simpa only [if_neg divides] using step
        have qeq : q=p := by
          by_cases le : gp s ≤ p
          · exact max_eq_left le
          · exact False.elim (divides (by simpa only [q, max_eq_right (Nat.le_of_not_ge le)] using hdS))
        obtain ⟨t,hkt⟩ := Nat.dvd_of_mem_primeFactorsList hkmem
        have htpos : 0<t := Nat.pos_of_mul_pos_left (show 0<p*t by omega)
        have htodd : Odd t := (Nat.odd_mul.mp (hkt ▸ ho)).2
        have htbig : 64≤t*(p*w) := by calc
          64 ≤ k*w := big
          _ = t*(p*w) := by rw [hkt]; ring
        have divred : k*s/q = t*s := by
          rw [qeq, hkt, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
        rw [divred, show k*b=t*(p*b) by rw [hkt]; ring,
          show k*w=t*(p*w) by rw [hkt]; ring]
        simp only [Bool.and_eq_true_iff, Bool.or_eq_true_iff, decide_eq_true_eq] at branch
        obtain ⟨⟨⟨single,r3⟩,r5⟩,r7⟩ := branch
        by_cases ht1 : t=1
        · subst t
          simp only [one_mul] at htbig ⊢
          exact concrete_sound _ _ _ _ (single.resolve_left (by omega))
        · have ht : 1<t := by omega
          have hmem : gp t ∈ k.primeFactorsList := by
            rw [hkt]
            exact Nat.mem_primeFactorsList_mul_right (gp_mem ht) hp.ne_zero
          have hle : gp t ≤ p := (gp_bound hmem).trans_eq hgp
          have ht7 : gp t ≤ 7 := hle.trans h7
          have acc : scaled d (p*b) s (p*w) (gp t) := by
            rcases gp_cases ht htodd ht7 with e|e|e
            · rw [e]; exact r3.resolve_left (by omega)
            · rw [e]; exact r5.resolve_left (by omega)
            · rw [e]; exact r7.resolve_left (by omega)
          exact ih (p*b) s (p*w) (gp t) t (Nat.mul_pos hp.pos hb) (by omega)
            ht htodd rfl ht7 htbig acc
  have hs : 1<a+b := by omega
  have smooth : gp (a+b)≤7 := sm _ (Nat.mem_primeFactorsList_mul_right (gp_mem hs) (by omega))
  have row := List.all_eq_true.mp allRows (a+b) (List.mem_range.mpr (by omega))
  simp only [if_pos smooth] at row
  have val := List.all_eq_true.mp row a (List.mem_range.mpr (by omega))
  have baseOdd : a%2=1 ∨ b%2=1 :=
    ho.elim (fun h => Or.inl (Nat.odd_iff.mp (Nat.odd_mul.mp h).2))
      (fun h => Or.inr (Nat.odd_iff.mp (Nat.odd_mul.mp h).2))
  have ok : 0<a ∧ a<a+b ∧ (a%2=1 ∨ (a+b-a)%2=1) := by
    simpa only [Nat.add_sub_cancel_left] using And.intro ha (And.intro (show a<a+b by omega) baseOdd)
  simp only [sample, if_pos ok, Nat.add_sub_cancel_left, Bool.and_eq_true_iff,
    Bool.or_eq_true_iff, decide_eq_true_eq] at val
  obtain ⟨⟨⟨small,s3⟩,s5⟩,s7⟩ := val
  change Hit (k*a) (k*b) (k*(a+b))
  by_cases one : k=1
  · subst k
    simp only [one_mul] at big ⊢
    exact concrete_sound _ _ _ _ (small.resolve_left (by omega))
  have hk1 : 1<k := by omega
  have kOdd : Odd k := ho.elim (fun h => (Nat.odd_mul.mp h).1) (fun h => (Nat.odd_mul.mp h).1)
  have k7 : gp k ≤7 := sm _ (Nat.mem_primeFactorsList_mul_left (gp_mem hk1) (by omega))
  rcases gp_cases hk1 kOdd k7 with e|e|e
  · exact scaled_sound 5 a b (a+b) 3 k ha hb hk1 kOdd e (by decide) big s3
  · exact scaled_sound 5 a b (a+b) 5 k ha hb hk1 kOdd e (by decide) big s5
  · exact scaled_sound 5 a b (a+b) 7 k ha hb hk1 kOdd e (by decide) big s7

/- A single computation on the base pair covers every odd multiplier. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem bounded_smooth_return (a b k : ℕ) (ha : 0<a) (hb : 0<b) (hk : 0<k)
    (ho : Odd (k*a) ∨ Odd (k*b)) (cap : a+b≤128)
    (sm : ∀ p ∈ (k*(a+b)).primeFactorsList, p≤7) (big : 64≤k*(a+b)) :
    ∃ i : ℕ, (∀ p ∈ (term (k*a) (k*b) i + term (k*a) (k*b) (i+1)).primeFactorsList, p≤7) ∧
      2*(term (k*a) (k*b) i + term (k*a) (k*b) (i+1)) ≤ k*(a+b) := by
  -- Each 13-bit field stores the largest prime factor at the corresponding index.
  let flags : ℕ := 0x220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac
  let tab : ℕ := 0x1d9841e4fa00d02980ae4f20c5051822c00e49d9398c4e4e203b00685440b2083014a4d4c4601f150827422a06b10582d475a00792fa4bcc3e02f03f807407a24b09ca4ac026017929810c412125036811c75249306fa49412e00d923a48cc2e0a700880a6482049056874c03a1850b3a47426e03591b809409e0e9308822646206100982cc05e48b915807e452053306819474202b911834c02201d90f8c1643a03d033852c0e20c10d2873cc0e05914a840404a011021a41e41a00b04aa4140262410238c0452648101a873434600308780bc26647f8fd80ec0d6017024804e3ea17f1cba3e4bf60298f780442c2025045a3d41060bf8f3813c3fa0e507881b418e00d01ea3bc21a07f1468724be623b8eb8be40a60a3006a3a63a201303080d403e0431c7805c13a239014803638a17b8e1a3840ca04701d8bd41de0e302ca3742ba0071c5a36cbce067062825c50e11b0fb812416a01d8d5804c1120718d383ee34a46901580f634202f0ad80a414e0178cd8bbc06a233027a32c5060050cc82b4bb611900f81ae31a4630f98704086011140a30c02e03b8c1814e3020072eaa2fc04a175059a2f408e02b08382540da45d2e8807405e01f8b78184b9e0df0068b9e2d222d005820c0920358b18164b9608b8af804c0fe0652e4a2b62b202506084f403a4551bb8b8c03e11506986ec0ce029074a29407604f8a3810e28a0110f580bc4ee0171b9a27cb7e44f0c8801e27201d038a26c6e216f012811c14600b0298b7625a09d092803417e03d89386dc02644903580ac6da0890f384e42a204904b831cb66223003800e22a445017805c20200d0c680ec0c24438858b5c0b206d2d6a20e20a00b02184dcb5601107280761fa43f00b80d409e0b5032829cb4e01f87983c61e210f00883144d601302386c404a21d873819c15a02f041a1c412a00513481fcb3e0531af8b3c1c600b0ef86bc116167024a1a405210d0a583bc02e02b2cc84ce1920b31ad81c406a02513280361820432caa17c6b201185da174b2606b0c2807c05e42d009a16616205985780f4b1e06107d813c6aa02900ea14e14a047851a1440560130128b1613a42703680444be03b0448304236425849819612203504e828c1be16100581240a601784380be10a0972c0a10401a00b033a0fc0860d383d80960f201f08c80ac2fe00d839869407a10712c8af403a41b0e982fe0d2007009a0ccaee4191a383a44ae08303f868c08e15d027805c03e20b02c80a40e2013063a0a60a201d053a09c0d6095030822c2f62090e7a08c02215b05aa08409200d81f802e07a40f08a810e0720ad128814c39a03d00e8acc67a0252b281b40ca017815a05418a02f19d80d604a40900880ee04202b80fa03c01640700f839427a0672ae811c16600719b8044392101807822449604f012a01466a0130ba8494aae0298018aac1e20020068165ffa01f7fd866405e049021838c0563fd2a8827406a0117f79fdc12e3fb0518185fd21fd01d809427207102981ac21e07f0778a9410601d0149fb5fb200d1959fac1823f57e98015fa2017023804465215109b80bc3820651208a842de3f10869f840da007045807c09e0357dd80f402e1f704a9f6df6a0437d980a40ce0fb024837df5a03b05f86441a60a77d39f4c0b200d7d18075f420050159f3c4760250179f340161f3099804df2a3e50dd9f2463a05311c82d4a5e0c705680440c204701a9f0c11214b009863400e01f7bf8a5407a3df294846c1d200b0359eeca4e02b0388a4c0860130db813c2ce02f7b59ed420e01d7b381244660c503282cc0fe029189846402e3d77ad820deb21eb008825c13a06d7a980d4a360077a78a35e9a05900e819c0560a37a3805ca2e3d17a1807c08e03d28a9e7c0a600d1169e743621e701480ec1ca08b2888615e6200300b810c04a3cb0b08a1de520610d78455e4a01300f8254a1600b02780ac0923c72849e3460a01778b9e2c01a0c10718a0c03a0f108080bde1a06b785802ca060257838a0460201f01e81c414e0050ae81949fe08901d811ddf21df27e85fc44601d02c9de40220ef7778035dda0bf021814c2b60350369dcc0523b903381fc24a01101782b45f213d76d9db416a013041834ddaa04900b843dda204f06f85ec34a3b310e89dc5ea02b03080f418e0077619d849d603b04b80940160290d18075d7209d75b84341f63ad023804dd6202f0599d5c0221391779d5411604300f80141463a92709d440d600d0629d3c05601174d81640ca1d30299d2dd2a13701485d40e20e9747805c12a0130249d1407a01f74380340763a117389ac09e01d26a80d5cfa0670a881b40261cf00b89a5cea02504480adce200b1719cdc99e04773580a403e1cd266818408613303f841c33201708d8995cba397003829dcb201172b85bc98e08306080bc5ba0e50129c9c41603d72580ec06a1c9015807423205326081240b20131049c7c00a38f71d897c29600d25e81adc6a06516b813c15a0e3717802c17e38b00f809403a0977139c4c08e0b5017810dc42071078822dc3a02b04e804c32202970b89640ce0352589c2422a00501e84040da01f167895dc121c1009859c0c2017069828c1de0076ff831dbfa0b32549bf40920950069bec31a02f6f980440a60df0149bdc03e00b0fe82249460596f38945bca07f0279bc4026025021811c01a3776ed831458a1bb24e805dbaa03b6e980f4106011032807db9a3730358585b920076e380ac05e371087892c3ee00b00b9b7db7a12501283ec9261b76db803403a36d0539b6457a049038819c30a0076d580d421a0170749b4c3e60616d1857491606d09e814c0520430159b3407601d02380bc07a04f045830412e01f02c856db1a0116c59b140161b16c38905b0a0ad240804db0200315982748fe35f00e805daf21af0bf9aec06a02909c9ae404a02b05a82fc3d635b0728195ad200d024801c0fe35904a88ec11206b05180ec26e0130839ab408603d15588e5aaa3550bd807c3ce0476a7820c1c6025029801c1660110339a8c09e11b0309a8403a03569f81c5a7a00b2349a7454a02f063816402e00d03688cc2660d300283c5a5a11969585448c61a5012804454201d01d80a5a4200768f81242ea34701e80ac3be1a322e810c18a01f68983bc1be01368788b42020a701a9a1408e08b00e9a0c0ca0116818095a0200d22a99fc02611567d825c05205367b813c0d633d00899e59e2017015852c89e33b675807452a03b0b781fd9ca00b671818413a06714980f40b233722480bc02e08905680d4092335021888c18202922282540e200d041999488619966381b43a602b005811c51a01107d83a487e0a365d82d597202500f996d96a10f659803402601d05f887407632b017995439e005027994c0a6329143802c07a0650b3804d93a10d0e6993405601f09282cd92a0170129925922043141991c02204900981ad912191216839450205964199040c20050e480a411602f02398f40ce01363b807484e31d63980ec01a0c721280ad8da035008838c2c218d03f805c14e03d04b84f58c200b62f98bc1a607162d807c0da04f00698ac05210713b814c8360c5044801c08631320c803404a0830e0988c2ba09d024882d882007009987c1e201d03284e412a01701d882400a0470ad837d86200d617985c81e02902c82b423618501e84dd84a025077984402e06103580bc37601f204983414602b135804480e30508c819d8220c1003981c4d2101605810c09e00b603804c16a30101480d436e00302984cc03e03b5fd81244ca17f1fe97ed7ea01100b822c7f60bf01787f408e06d03880f57d207f08a97cc03a2f905980357c20131fa807d7ba01712f80a42a217b0d881941d22f51f881640160075e7979c06a0975e587dc35e01d02182241060fb5e180ac07602f030829c4b22ef006813d7720055db976c04a06b12b87cc0920111f2805c07a053033975418e17504e811c21e0950a597441ca01f008973c7be2e75cd802d732035015972c4a20135c9972405e025086807571a2e3062834d71202907180ec7ae0430d287ac03e01703696fc15a0075bd81c40b216f125828c3462dd1e884940ca03d5b7804c01a02b027879c0fe04904596cd6ca00301a80bc79600d02381856ba2d700996b40a600b5ab96ac78e01d06f805d6a20b5060969c20e0f101d80440d60135a3809448206700f820c08600559f967c1122cf00b877c02216700e80a412e0ef01e966417e0b30cc80d565a00d1dc965565201111d964c27a01f591804c04a059024963c47204f58d807476604705380ad62a2c500381b562203b04a846c05206508082740e21611d6814c03e02f581960427200b119810c0c20251d4846406a00d0c880f40222bd579874d5e200709b95dd5da0e901581fc02615d573807d5ca0291d0831c45a01d00b81ac0ce08b0c6873d5b215b012812407600b051845408e0ad567873409e2b309995941f601702c831472e03500e804558202b041802d57a0e5021957407a007069872556a089029809402e013111955c71e2ab555803555201f03280bc0da0e30c2954471601154f825c02606105a80ed53207154b843c0562a554980a443a00d01a8304092005545811c03e151005870550a2a100b843550200753f813c16603d53d82542fe043017819d4ea0df03582fc0160a7537816413a01d03f80ac052025533802c6ee01353186ed4c205301d94bc2f601107880d46e614b52b801c02e2951b894a411600b00e949c24a29300f86dd49202f1b6841c1de049023819400e02901e805d47a083030804547206d105946c08628d0ba80754620a3027945c41201f044945402200d03886c406a03b056944544200350f80946be28706386bc05e013014942c0b202b50994246b601703380340a62831ac84042de06b04b940c02628107480f418a0051aa93fd3fa04702493f404a01d4fb80453ea00d08d810c3fa0354f780a401607f4f580bc07613d00682d412a0d34f1805c23204f00986940ca27700e81853b200707293ac68e0250fb868c2ce09d00f83ec18201303682cc14e1394e3822c07a00500893841c600d0f980ac22a05901a814c10613719e81c408e01705f812467601f02180ed35a26b00593553520670b0804c66e2694d1822403a00b19a933c0d60294cd933401a1330f586641be265015801c09e0114c7931c14602f0ae809531203d08780d530a01d0f3930465601300880142b625f19492f40c20654bb82b421a00b01d807d2e209700b811c0fe0434b583c409202b029864404a25902c92c400e0054af81b405e2570ef804d2b201718e83bd2aa0c700f92a406a0954a7863529a01101e80a529200b009928c0e22514a1813c0ce02508380340560c5045927462603b0a8820d26a01f04e81ac16a00749780bc03a24b495805c086125023924d24a00d491829c0520490e9861523a03501283a4112061059922c03e05303280ac1a601d18280f42960c10e78164202011483802d20a241180920439a00301791fc07601700985fd1f202900880951ea0bf02783940da00d47781fc39223b17c828d1d201301a810c02e23900685ed1c204717a838d1ba00746d819c12e11b024807402607107d91a407a02f014805c5de233465801415a119035918c38201146180ec0a600745f85d517a02b04a917403a01f030837c5ce22d04180d40b208b009819515a02509e91545c61150dd80a514a04f021804405e01744f913c00e01d44d85bc08e00b16e827401a03d0db912405608909c812418e223001911402e00d01d910c5ae06d441802c26e01100e90fc06a0b5053807c1e210f062804c36221d03380bd0e200503f814c59e00b0d7859d0d210d07780ac2660b3038809401a04342f80450ba06b00f90b50b205901e818409e029429811d0a2013162909c02203b06090940ca0350518584092017017825d08200b41f834c04a01f015803434a10715e906c17e00741990641d20830d1857402e20b014804d05201d4138254116209411856d04200d005903c0860ad02980f4566025036805d02a02f01a902407602b407901c1ca067023801c022101044813d00a01309280a455600202c807c3320490718ff413a0113fb8fec0c21fd01281c40d607f1528074fda00d3f58fd400a017008854405e0651508fc4fc200700f80d407a1f73ed810c0520fb06f80ec3220a73e9803403a0053e78094f9a1f30098f94f9205305a831c0220473e1852c31a01f14a8f7c23600b3dd80ac52601302780bcf6a01d024831416602908c8f5c1061eb04b81b406a00714681640ce0a300b8f4403e03d3cf8034f3a1e701d822c30a0030218f2c50e06108a804c12a00b0158f1cf1a0173c583045060f101781ac016025140807c0e2005032822408e1df0bf8074ef20ef00682fc0a60353b98ee40fe01105684f4eda013069812421e04f0bd8ecc4ee02b01e801cec203b01280a403a09d0868eb402602f3ab84e4eaa0430028ea4ea200d3a780440b21d33a584dc2ea0e900b804ce8a01f0068e844d601d01a819c0da1cf134809405600b39b811c0521cd03084cc20e0171328e5c14e0110b7820c05e0e539380f40761c900e814c09201338f8e3c4be00d035819409e0e30058e2c04a09738982d408607104580ac02602912c80d4e12005080807c4ae1c10b3805c14600706382ccdfa09537d80bc0220df37b802c11205912881fcde20250238ddc18a1bb00b80ec07a01100f8dcc2c20070158dc449600b36f84941f61b70068db4db2049033801c06a01736981842ba06d029810cd9a01d017813c18201f0ad8044d8a1b112082b402600304e8d7c02e1af35d80a4d7202b05f8d6c0ca00d0038d6447606b01d804cd5a03d11c8d5403e047041809400e011351846cd42035038802cd3a02f02c80344660d307884642a21a500880740520070248d1c0561a3021807c1de013116829cd0a08b341804404a00d33f845412e0530278cf4cf20170a58cec03a03b03f802c0c206701e8cdc05e08901a8cd444602904a8034cca19903680ac08e011074828c16a02532d843c01a01d10e8caccaa0053298ca40160650098434c9a01f059805cc9204332381240d61910728164c8200501480bcc7a01300e8c740760c701580d41c618d00b80f427a00b31781c403e04f315841c0a60c50038c4c01a083311827441600730f8074272017104811c1be00d30b80a415a18509b8094c22061017807cc1a02b0088c140ce0c1303840408600b0098c0406a00309980ec09217f2fd80441160bf0fe81b407a07f2f98be401a01300f805c05217b0328bd40b20072f3825c3ee01d04483ec05602f0538bbc09e0052ed81ac3e601100b814cbaa1750238254ba201f2e78b9c0160352e5804cb9202500e8b8c1a602901d810c3d60172df801c0e216f0518b7424a03d00980ac3ce0492d9800c05e00d0308b5cb5a00b2d5807402e0b52d383c4022013012819c1060052cf8b3c3be16701483bcb320b301a8034b2a0112c9807c0260592c7813c03a0470158b140da03b08d819413a16102980bcb0200b021809423200d01e8af43a60072bb83a40fe15d00f80a418e01d035822c39e15b024802c22a0ad0e68accaca01706280d402202b0058394aba0070e4822404a0132ab8aac01a01f017838caa201104b81840760710878a9405200d060801408e1510e08a8421a00702780f412a043033837c17e0a702c8074056025005804c376053297804406a14b0038a54a5200b2938a4c36e02f08381240ca02900b820c02206d28d8a3403a0a328b807ca2a00d0d880eca220030128a1c35e01328580aca120170068a0c20206b2818a0407a00527f811c9fa01d008803408603501481fc05e13d05a834c02e04f0d289dc0c2007275809434609d07d804c16613904580149c200d01581640a6137038805c09201f01d89ac9aa06700989a411200b26780a499a1330cc899400e01126380bc04a03d01a8074982013002897c97a065056802c03e097023810c1e202b0c88964962005036895c026017077831c9520950c6804405200b251894409e025006831493a03b041807c0d6007017892c02e125249803414e0490c280d41d2061245814c05601d01e83040b2011005890490200323f805c2fe02901282fc1ca00d03f88ec14601302188e42f6047071801c0ce11b00e81c48d202f00b88cc00a11923180440760070ba80ac8ba01f06f88b406a08b03280948aa115014813c02201722780742de00b04e80f4892089024888c88a00d22181b401601121f82d403e10f009887405e005029802c2ce10d01582cc04a04300881ac85a05903080a408e01321380ec84a0350b0805c12e00b069807c01a10720d801c8320830ae882c02601d04a88242b600d20782b407a02500b80bc81202b203819c00e101027804c05200200f81247fa0111fd87f40e207f00e80347ea0170a881947e200701a87dc0860fb01d829c01a00501287cc7ca053063811c29601f1ef802c056013017807418a0291eb87ac0da00702c828c7a203d006879c1160031e5818402600b1e3805c1820f1035809403e005044877c03a0ef05f80d477201109e804c09204f1d980ac00e03b014827475a02f09c810c75200d008874c26e0e9009807c74201d033873c04a00b02387342660171cb80441060e501e87240a60131c780340ca0e31c5825c16a07101580a406a00500f870402e007059825405e0df00581640fe0251bb86ec0760111b9801c6e200b09286dc6da049003805c0c206d021807409e01f00886c415a0031af86bc05202b1ad80346b206b00980f46aa047012804423603500580bc01a0d308c869403a0071a3868c03e013053822c02200d08a814c67a01719d80ec01606719b822466a0290068664056011051809421e01d1958014652065086807c02e04302486440b2005017804c63a0c701a863407a00b038813c20e0c5189820c13a00700e805c08e00d014861404a06100f80ac60a0c1080802c60200301d85fc0220bf03681fc5f201300b85ec5ea00704b80741f602f17780140d601102985d412a01f17380d402602517180a408601700385bc5ba03d015812400600d16b802c03a0b5078804c0ce005167859c1de0b3006804403e059027811c58a03b032858405e00b012803457a007074857405201d045856c0160ad159805c06a02b072801c112013155807c1c601103081c454a00d002854454200701e810c1be0a700e8094026053008852c52a00b14980bc09202904181b451a0a300f8034076003143804c05601714181ac502005023807401a03503f84f41a604f13b801c04a09d00984e400a00d02c84dc02e01f135819c4d200b01484cc4ca01101780f403a01312f819401609702180ac4b200512b805c18e095008802c4a202506280ec03e007125849401a04901a81840a601d060804448200300b80a417e00d11d804c472047003846c0e202f1198464022007015807c45a08b012845409e01700e802c07a08911180340da01105a843c43a0050058434166043035816405201301d80d402e00b00f841c00e083105807441200d056809405e02b033840402600202480443fa07f006805c0ca0070fb83ec14e0050f9814c08e01f005804c03a0290f5801c14603d0f3800c0c200b00b83c404a0050ef83bc06a011009813c05603b04e80bc08600d0e983a403e01d0e7802c39a0170088394392013006838c12e071014801438200704a837c0b20250dd804400e00b0db812402e06d00e807c3620030d780ac01a06b01e811c022035017834c34a0070d1804c11600d029805c07606704480a4332011012807400a06500f810c322005009831c31a00b027831410600700b803430a06101583040160030bf82fc0fe0130bd801c03a02f00280442ea01f01a80940520170b780f409200d00582d40260050b382cc02205902380ec2c200b006801c2ba01d0ad82b402e02b003804c03e01103880342a2007021829c04a0530a5802c05e029036828c01a003009805c0d600500e80d427a04f003827427200d09b807c0ce00b099804407a013032825c05600500b825401602501d801c24a0490308074022003014803402604708d80bc23200700f822c22a017005822401a011087801421a04302c804c06a00b083820c03a00d01280ac20200200881fc02e00707d80140a601f00980a400e03d001802c1e2005077804409e03b01780341d201d005805c1ca01307181c400a00706f809402200b02481b403e00301581ac08e035069801c02600d00b819c05201100e8194086005063802c18a007006818418200305f804c00e02f008807c04a01701e803416a005059816407600b003807415a02b009804401a007053814c016029051800c02e00501a813c13a00d00f802c02201304b801412a025003812403a003006811c05e007045805c112011002810c02600b041803405600203f801c00a01f01480f401600500880ec01a01d00b804c0e2007012802c0da00303580d400e00d03380440ca005005801c0c200300980bc03e01700680140b200b00e80ac02200702980a400600502780340160130028094092003023801c02e011021802c01a002003807c07a00501d8074026007005800c06a00d008801400e003017805c00a00b015801c052005006804c04a003003804401600200f801403a007001803400a00300b802c00e005009800c022002002801c01a0030058014006002003800c00a0020018008002001
  let gp (n : ℕ) := if n<4736 then (tab >>> (13*n))%8192 else n.primeFactorsList.getLastD 1
  have eqn (n : ℕ) : gp n = n.primeFactorsList.getLastD 1 :=
    certify_table gp flags (fun _ hi => if_neg (by omega)) (by decide) (by decide) n
  let advance (n : ℕ) := if gp n=n then n else n/gp n
  have advance_eq (n : ℕ) : advance n = reduceSum n := by
    dsimp only [advance]
    rw [eqn]
    by_cases small : n<2
    · interval_cases n <;> simp [reduceSum]
    have test : n.Prime ↔ n.primeFactorsList.getLastD 1=n :=
      ⟨prime_largest, fun h => h ▸ Nat.prime_of_mem_primeFactorsList (largest_mem (by omega : 1<n))⟩
    by_cases pr : n.Prime
    · rw [if_pos (test.mp pr)]; exact (if_pos pr).symm
    · rw [if_neg (fun h => pr (test.mpr h))]; exact (if_neg pr).symm
  apply checked_orbits gp advance eqn advance_eq a b k ha hb hk ho cap sm big
  decide

private theorem even_reduce {s : ℕ} (h₁ : 4 ≤ s) (he : Even s) :
    0 < reduceSum s ∧ Even (reduceSum s) ∧ 2 * reduceSum s ≤ s := by
  have hdiv : 2 ∣ s := even_iff_two_dvd.mp he
  have hnot : ¬ s.Prime := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp hdiv
    omega
  have hfac := Nat.primeFactorsList_add_two (s - 2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ s), (Nat.minFac_eq_two_iff s).mpr hdiv] at hfac
  have hm : s.primeFactorsList.getLastD 1 ∈ (s / 2).primeFactorsList := by
    rw [hfac]
    cases hl : (s / 2).primeFactorsList with
    | nil => exact False.elim (((Nat.primeFactorsList_ne_nil _).mpr (by omega)) hl)
    | cons a l => simpa only [List.getLastD_cons] using (List.getLastD_mem_cons (l := l) (a := a))
  let p := s.primeFactorsList.getLastD 1
  have hp : 2 ≤ p := (Nat.prime_of_mem_primeFactorsList hm).two_le
  have hd : p ∣ s / 2 := Nat.dvd_of_mem_primeFactorsList hm
  have hsum : 2 * (s / 2) = s := Nat.mul_div_cancel' hdiv
  have hq : 0 < (s / 2) / p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)
  have heq : s / p = 2 * ((s / 2) / p) := by
    calc s / p = (2 * (s / 2)) / p := congrArg (· / p) hsum.symm
         _ = _ := Nat.mul_div_assoc 2 hd
  change 0 < (if s.Prime then s else s / p) ∧ _
  simp only [reduceSum, if_neg hnot]
  change 0 < s / p ∧ Even (s / p) ∧ 2 * (s / p) ≤ s
  refine ⟨by omega, ⟨(s / 2) / p, by omega⟩, ?_⟩
  calc 2 * (s / p) ≤ p * (s / p) := Nat.mul_le_mul_right _ hp
       _ ≤ s := Nat.mul_div_le s p

/-- For an averaging recurrence the three tie-breaking cases distinguish
which of the two most recent entries attains the maximum. -/
private theorem averaging_step_decreases (a b c : ℕ) (hc : 2 * c ≤ a + b)
    (hn : ¬ (a = b ∧ c = b)) :
    3 * max b c + (if b = c then 2 else if b < c then 1 else 0) <
      3 * max a b + (if a = b then 2 else if a < b then 1 else 0) := by
  split_ifs <;> omega

private theorem fixed_tail (a : ℕ) (h : reduceSum (a + a) = a) : ∀ n, term a a n = a := by
  intro n
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    change reduceSum (term a a n + term a a (n+1)) = a
    rwa [h₀, h₁]

private theorem even_seeds_stabilize (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (ea : Even a) (eb : Even b) :
    ∃ i : ℕ, ∀ m ≥ i, term a b m = term a b i := by
  let rank (x y : ℕ) := 3 * max x y + (if x = y then 2 else if x < y then 1 else 0)
  have descent : ∀ r x y : ℕ, rank x y = r → 0 < x → 0 < y → Even x → Even y →
      ∃ i : ℕ, ∀ m ≥ i, term x y m = term x y i := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x y hr hx hy ex ey
      let z := reduceSum (x + y)
      by_cases fixed : x = y ∧ z = y
      · obtain ⟨rfl, hz⟩ := fixed
        exact ⟨0, fun n _ => fixed_tail _ hz n⟩
      have hxy : 4 ≤ x + y := by
        obtain ⟨u, hu⟩ := ex
        obtain ⟨v, hv⟩ := ey
        omega
      obtain ⟨hz, ez, bound⟩ := even_reduce hxy (ex.add ey)
      have lower : rank y z < r := hr ▸ averaging_step_decreases x y z bound fixed
      obtain ⟨i, hi⟩ := ih _ lower y z rfl hy hz ey ez
      refine ⟨1+i, ?_⟩
      intro m hm
      obtain ⟨k, rfl⟩ : ∃ k, m = 1+k := ⟨m-1, by omega⟩
      have eqn (k : ℕ) : term y z k = term x y (1+k) := shift x y 1 k
      rw [← eqn, ← eqn]
      exact hi k (by omega)
  exact descent _ a b rfl ha hb ea eb


private theorem weighted_box {v w : ℕ×ℕ} {a b c d : ℕ} (ha : 0<a) (hb : 0<b)
    (hv : 0<v.1) (_hw : 0<v.2) (hfit : w.1<v.2 ∧ w.2*(v.1+v.2)<d*v.1*v.2) (hc : d*c ≤ a+b) :
    max (w.1*b) (w.2*c) < max (v.1*a) (v.2*b) := by
  let m := max (v.1*a) (v.2*b)
  have h₁ : v.1*a≤ m := le_max_left _ _
  have h₂ : v.2*b≤ m := le_max_right _ _
  have mp : 0< m := lt_of_lt_of_le (Nat.mul_pos hv ha) h₁
  apply max_lt
  · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hfit.1 hb) h₂
  · have big : d*(v.1*v.2)*(w.2*c) < d*(v.1*v.2)*m := calc
      _ = w.2*(v.1*v.2)*(d*c) := by ring
      _ ≤ w.2*(v.1*v.2)*(a+b) := Nat.mul_le_mul_left _ hc
      _ = w.2*(v.2*(v.1*a)+v.1*(v.2*b)) := by ring
      _ ≤ w.2*(v.2*m+v.1*m) := Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.mul_le_mul_left _ h₂))
      _ = (w.2*(v.1+v.2))*m := by ring
      _ < (d*v.1*v.2)*m := Nat.mul_lt_mul_of_pos_right hfit.2 mp
      _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_left big

private theorem primeRes (p : ℕ) (hp : p.Prime) (h : 7<p) : p%6=1 ∨ p%6=5 := by
  have nd2 : ¬2∣p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  have nd3 : ¬3∣p := fun hd => by rcases (Nat.dvd_prime hp).mp hd with h'|h' <;> omega
  omega

/-- Outside the smooth states the residue-class weights of the merged
A117339.R2.H1 proof decrease. Their minimum is 116 and their maximum is
3751, giving a bound on the first smooth sum itself. -/
private theorem bounded_entry (a b : ℕ) (ha : 0<a) (hb : 0<b) : ∃ i : ℕ,
    (∀ p ∈ (term a b i+term a b (i+1)).primeFactorsList, p≤7) ∧
    term a b i+term a b (i+1) ≤ 65*max a b := by
  let weight (i j : Fin 6) : ℕ × ℕ :=
    ([(2143,3751), (776,177), (2143,3751), (2143,3751), (2143,3751), (776,177), (226,908), (173,142), (140,742), (116,896), (140,742), (173,232), (2143,3751), (616,117), (2143,3751), (653,1039), (2143,3751), (616,396), (2143,3751), (868,375), (774,937), (2143,3751), (774,937), (868,375), (2143,3751), (616,396), (2143,3751), (653,1039), (2143,3751), (616,117), (226,908), (173,232), (140,742), (116,896), (140,742), (173,142)] : List (ℕ×ℕ))[6*i.val+j.val]!
  let res (z : ℕ) : Fin 6 := ⟨z%6,by omega⟩
  let score (x y : ℕ) :=
    let w := weight (res x) (res y)
    max (w.1*x) (w.2*y)
  let fits (v w : ℕ×ℕ) (d : ℕ) : Prop := w.1<v.2 ∧ w.2*(v.1+v.2)<d*v.1*v.2
  let inst (v w : ℕ×ℕ) (d : ℕ) : Decidable (fits v w d) := by dsimp [fits]; infer_instance
  have limits : ∀ i j : Fin 6, let w := weight i j
      116≤w.1 ∧ 116≤w.2 ∧ w.1≤3751 ∧ w.2≤3751 := by decide
  have table : ∀ i j t : Fin 6,
    (((i.val+j.val)%6=t.val ∧ (t.val=1 ∨ t.val=5)) → fits (weight i j) (weight j t) 1) ∧
    (((i.val+j.val)%6=t.val ∨ (i.val+j.val+t.val)%6=0) → fits (weight i j) (weight j t) 11) := by decide
  clear_value weight
  have descent {a b : ℕ} (ha : 0<a) (hb : 0<b)
      (rough : ∃ p ∈ (a+b).primeFactorsList, 7<p) :
      0<reduceSum (a+b) ∧ score b (reduceSum (a+b)) < score a b := by
    obtain ⟨p,hp,big⟩ := rough
    let n := a+b
    have hn : 7<n := lt_of_lt_of_le big (Nat.le_of_dvd (by dsimp [n]; omega) (Nat.dvd_of_mem_primeFactorsList hp))
    let i := res a
    let j := res b
    have v := limits i j
    have sumres : (i.val+j.val)%6=n%6 := (Nat.add_mod a b 6).symm
    by_cases prime : n.Prime
    · have eq : reduceSum (a+b)=n := if_pos prime
      rw [eq]
      refine ⟨by omega,?_⟩
      apply weighted_box ha hb (by have := v.1; omega) (by have := v.2.1; omega) ((table i j (res n)).1 ⟨sumres,primeRes n prime hn⟩)
      simp [n]
    · have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
      let q := n.primeFactorsList.getLast ne
      have mem : q ∈ n.primeFactorsList := List.getLast_mem ne
      have pq := Nat.prime_of_mem_primeFactorsList mem
      have hle : p≤q := (List.isChain_iff_pairwise.mp (Nat.isChain_primeFactorsList n)).rel_getLast hp
      have qr := primeRes q pq (by omega)
      have qmin : 11≤q := by omega
      let c := n/q
      have hd := Nat.dvd_of_mem_primeFactorsList mem
      have hc : 0<c := Nat.div_pos (Nat.le_of_dvd (by omega) hd) pq.pos
      have exactProd : c*q=n := Nat.div_mul_cancel hd
      have lastD (l : List ℕ) (h : l≠[]) : l.getLastD 1=l.getLast h := by cases l <;> first | contradiction | rfl
      have eq : reduceSum (a+b)=c := by
        change (if n.Prime then n else n/n.primeFactorsList.getLastD 1) = n/n.primeFactorsList.getLast ne
        rw [if_neg prime,lastD _ ne]
      rw [eq]
      refine ⟨hc,?_⟩
      have rem : (c%6*(q%6))%6=n%6 := by rw [← Nat.mul_mod,exactProd]
      have edge : (i.val+j.val)%6=(res c).val ∨ (i.val+j.val+(res c).val)%6=0 := by
        change (i.val+j.val)%6=c%6 ∨ (i.val+j.val+c%6)%6=0
        rcases qr with h|h <;> rw [h] at rem <;> omega
      apply weighted_box ha hb (by have := v.1; omega) (by have := v.2.1; omega) ((table i j (res c)).2 edge)
      calc
        11*c = c*11 := Nat.mul_comm _ _
        _ ≤ c*q := Nat.mul_le_mul_left c qmin
        _ = a+b := exactProd


  have reach (m x y : ℕ) (eq : score x y=m) (hx : 0<x) (hy : 0<y) :
      ∃ i : ℕ, (∀ p ∈ (term x y i+term x y (i+1)).primeFactorsList, p≤7) ∧
        score (term x y i) (term x y (i+1)) ≤ m := by
    induction m using Nat.strong_induction_on generalizing x y with
    | h m ih =>
      by_cases ok : ∀ p ∈ (x+y).primeFactorsList, p≤7
      · exact ⟨0,ok,eq.le⟩
      push Not at ok
      obtain ⟨hc,lt⟩ := descent hx hy ok
      rw [eq] at lt
      obtain ⟨i,si,bi⟩ := ih _ lt y _ rfl hy hc
      have lift (t : ℕ) : term y (reduceSum (x+y)) t=term x y (1+t) := shift x y 1 t
      rw [lift,lift] at si bi
      exact ⟨1+i,by simpa only [Nat.add_assoc] using si,by simpa only [Nat.add_assoc] using bi.trans lt.le⟩
  obtain ⟨i,si,bi⟩ := reach _ a b rfl ha hb
  let x := term a b i
  let y := term a b (i+1)
  change score x y ≤ score a b at bi
  refine ⟨i,si,?_⟩
  change x+y≤65*max a b
  have L := limits (res a) (res b)
  have U : score a b≤3751*max a b :=
    max_le (Nat.mul_le_mul L.2.2.1 (le_max_left a b)) (Nat.mul_le_mul L.2.2.2 (le_max_right a b))
  have V := limits (res x) (res y)
  have XX : 116*x ≤ score x y := (Nat.mul_le_mul_right x V.1).trans (le_max_left _ _)
  have YY : 116*y ≤ score x y := (Nat.mul_le_mul_right y V.2.1).trans (le_max_right _ _)
  omega

/-- A nontrivial odd common factor forces a contraction by at least three.
The new common factor loses at most one entry of its prime factorization. -/
private theorem shared_step (k u v : ℕ) (hk : 1<k) (odd : Odd k) (hu : 0<u) (hv : 0<v) :
    3*reduceSum (k*u+k*v) ≤ k*u+k*v ∧
    ∃ l x y : ℕ, 0<l ∧ Odd l ∧ 0<x ∧ 0<y ∧ k*v=l*x ∧ reduceSum (k*u+k*v)=l*y ∧
      k.primeFactorsList.length ≤ l.primeFactorsList.length+1 := by
  let s := u+v
  let q := (k*s).primeFactorsList.getLastD 1
  let r := k.primeFactorsList.getLastD 1
  have hs : 1<s := by dsimp [s]; omega
  have hks : 1<k*s := by nlinarith
  have hm : q ∈ (k*s).primeFactorsList := largest_mem hks
  have hq := Nat.prime_of_mem_primeFactorsList hm
  have dq := Nat.dvd_of_mem_primeFactorsList hm
  have hr : r ∈ k.primeFactorsList := largest_mem hk
  have rne : r≠2 := by
    intro e
    have hd := Nat.dvd_of_mem_primeFactorsList hr
    rw [e] at hd
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hd)
  have r2 := (Nat.prime_of_mem_primeFactorsList hr).two_le
  have rq : r≤q := largest_bound (Nat.mem_primeFactorsList_mul_left hr (by omega : s≠0))
  have q3 : 3≤q := by omega
  have red : reduceSum (k*u+k*v)=k*s/q := by
    rw [← Nat.mul_add]
    exact if_neg (Nat.not_prime_mul (by omega) (by omega))
  constructor
  · rw [red,← Nat.mul_add]
    exact (Nat.mul_le_mul_right _ q3).trans (Nat.mul_div_le _ _)
  by_cases ds : q ∣ s
  · refine ⟨k,v,s/q,by omega,odd,hv,Nat.div_pos (Nat.le_of_dvd (by omega) ds) hq.pos,rfl,?_,by omega⟩
    rw [red,Nat.mul_div_assoc _ ds]
  have dk : q∣k := (hq.dvd_mul.mp dq).resolve_right ds
  obtain ⟨l,kl⟩ := dk
  have hl : 0<l := Nat.pos_of_mul_pos_left (show 0<q*l by omega)
  have ol : Odd l := (Nat.odd_mul.mp (kl ▸ odd)).2
  refine ⟨l,q*v,s,hl,ol,Nat.mul_pos hq.pos hv,by omega,by rw [kl]; ring,?_,?_⟩
  · rw [red,kl,Nat.mul_assoc,Nat.mul_div_cancel_left _ hq.pos]
  · rw [kl]
    have len := (Nat.perm_primeFactorsList_mul hq.ne_zero (Nat.ne_of_gt hl)).length_eq
    rw [Nat.primeFactorsList_prime hq, List.length_append, List.length_singleton] at len
    omega

private theorem positive_term (a b : ℕ) (ha : 0<a) (hb : 0<b) (n : ℕ) : 0<term a b n := by
  induction n using Nat.twoStepInduction with
  | zero => exact ha
  | one => exact hb
  | more n h₀ h₁ =>
    let s := term a b n + term a b (n+1)
    have big : 1<s := by dsimp [s]; omega
    change 0<(if s.Prime then s else s/s.primeFactorsList.getLastD 1)
    split_ifs
    · omega
    · have mem := largest_mem big
      exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactorsList mem))
        (Nat.prime_of_mem_primeFactorsList mem).pos

/-- Eighteen shared odd prime factors, counted with multiplicity, suffice
for halving. Neither the starting sum nor the primitive pair is restricted. -/
theorem large_multiplier_return (k u v : ℕ) (hk : 0<k) (odd : Odd k) (hu : 0<u) (hv : 0<v)
    (many : 18≤k.primeFactorsList.length) : ∃ i : ℕ,
    (∀ p ∈ (term (k*u) (k*v) i+term (k*u) (k*v) (i+1)).primeFactorsList, p≤7) ∧
    2*(term (k*u) (k*v) i+term (k*u) (k*v) (i+1)) ≤ k*u+k*v := by
  -- If 3z≤A+B, the form c*B+d*z is bounded by (d*A+(3c+d)*B)/3.
  let W (n : ℕ) (pair : ℕ×ℕ) : ℕ×ℕ :=
    Nat.rec pair (fun _ w => (w.2,3*w.1+w.2)) n
  have linear (n k u v : ℕ) (hk : 0<k) (ok : Odd k) (hu : 0<u) (hv : 0<v)
      (count : n≤k.primeFactorsList.length) (c d : ℕ) :
      3^n*(c*term (k*u) (k*v) n+d*term (k*u) (k*v) (n+1)) ≤
        (W n (c,d)).1*(k*u)+(W n (c,d)).2*(k*v) := by
    induction n generalizing k u v with
    | zero => simp [W,term]
    | succ n ih =>
      have kbig : 1<k := by
        by_contra! no
        have e : k=1 := by omega
        simp [e] at count
      obtain ⟨three,l,x,y,hl,ol,hx,hy,ex,ey,lcount⟩ := shared_step k u v kbig ok hu hv
      have shrunk := ih l x y hl ol hx hy (by omega)
      have lift (j : ℕ) : term (l*x) (l*y) j = term (k*u) (k*v) (1+j) := by
        rw [←ex,←ey]
        exact shift (k*u) (k*v) 1 j
      have e₁ := lift n
      have e₂ := lift (n+1)
      rw [show 1+n=n+1 by omega] at e₁
      rw [show 1+(n+1)=n+1+1 by omega] at e₂
      rw [←e₁,←e₂]
      let form := c*term (l*x) (l*y) n+d*term (l*x) (l*y) (n+1)
      let w := W n (c,d)
      change 3^n*form ≤ w.1*(l*x)+w.2*(l*y) at shrunk
      change 3^(n+1)*form ≤ w.2*(k*u)+(3*w.1+w.2)*(k*v)
      rw [←ex,←ey] at shrunk
      calc
        3^(n+1)*form = 3*(3^n*form) := by ring
        _ ≤ 3*(w.1*(k*v)+w.2*reduceSum (k*u+k*v)) := Nat.mul_le_mul_left _ shrunk
        _ = w.2*(3*reduceSum (k*u+k*v)) + 3*w.1*(k*v) := by ring
        _ ≤ w.2*(k*u+k*v)+3*w.1*(k*v) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ three) _
        _ = _ := by ring
  let x := term (k*u) (k*v) 18
  let y := term (k*u) (k*v) 19
  have a := linear 18 k u v hk odd hu hv many 1 0
  have b := linear 18 k u v hk odd hu hv many 0 1
  change 387420489*(1*x+0*y) ≤ 1197993*(k*u)+2758440*(k*v) at a
  change 387420489*(0*x+1*y) ≤ 919480*(k*u)+2117473*(k*v) at b
  simp only [one_mul,zero_mul,Nat.add_zero,Nat.zero_add] at a b
  have small : 130*max x y≤k*u+k*v := by omega
  obtain ⟨j,si,bi⟩ := bounded_entry x y (positive_term _ _ (Nat.mul_pos hk hu) (Nat.mul_pos hk hv) 18)
    (positive_term _ _ (Nat.mul_pos hk hu) (Nat.mul_pos hk hv) 19)
  have lift (t : ℕ) : term x y t = term (k*u) (k*v) (18+t) := shift _ _ 18 t
  rw [lift,lift] at si bi
  refine ⟨18+j,by simpa only [Nat.add_assoc] using si,?_⟩
  rw [Nat.add_assoc]
  omega

/-- Large coprime pairs with a 7-smooth sum must return to a 7-smooth sum no
larger than half the starting total. -/
def H1 : Prop := ∀ a b : ℕ, 0<a → 0<b → a.Coprime b → 128<a+b →
  (∀ p ∈ (a+b).primeFactorsList, p≤7) → ∃ i : ℕ,
  (∀ p ∈ (term a b i + term a b (i+1)).primeFactorsList, p≤7) ∧
    2*(term a b i + term a b (i+1)) ≤ a+b

/-- Above the certified primitive range, an odd nontrivial multiplier must
allow either immediate halving at a smooth return, or passage to a coprime
smooth pair whose total is at most the starting total. Only products of at
most seventeen primes from 3, 5 and 7 remain. -/
def H2 : Prop := ∀ u v k : ℕ, 0<u → 0<v → u.Coprime v → 128<u+v → 1<k → Odd k → k.primeFactorsList.length<18 →
  (∀ p ∈ (k*(u+v)).primeFactorsList, p≤7) → ∃ i : ℕ,
    let x := term (k*u) (k*v) i
    let y := term (k*u) (k*v) (i+1)
    (∀ p ∈ (x+y).primeFactorsList, p≤7) ∧
      (2*(x+y)≤k*(u+v) ∨ x.Coprime y ∧ x+y≤k*(u+v))

theorem main : H1 → H2 → OMA.R_oeis_a117339_R2_H2_R1.H1 := by
  intro primitive transfer a b ha hb smooth big
  by_cases both : Even a ∧ Even b
  · obtain ⟨i,hi⟩ := even_seeds_stabilize a b ha hb both.1 both.2
    exact ⟨i,Or.inr hi⟩
  have odd : Odd a ∨ Odd b := by simpa only [not_and_or,Nat.not_even_iff_odd] using both
  obtain ⟨k,u,v,hk,cp,au,bv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have ae : a=k*u := au.trans (Nat.mul_comm _ _)
  have be : b=k*v := bv.trans (Nat.mul_comm _ _)
  clear au bv
  subst a; subst b
  have hu : 0<u := Nat.pos_of_mul_pos_left ha
  have hv : 0<v := Nat.pos_of_mul_pos_left hb
  have e : k*u+k*v=k*(u+v) := (Nat.mul_add _ _ _).symm
  rw [e] at smooth big ⊢
  by_cases low : u+v≤128
  · obtain ⟨i,si,bi⟩ := bounded_smooth_return u v k hu hv hk odd low smooth big
    exact ⟨i,Or.inl ⟨si,by omega⟩⟩
  by_cases single : k=1
  · subst k
    simp only [one_mul] at smooth ⊢
    obtain ⟨i,si,bi⟩ := primitive u v hu hv cp (by omega) smooth
    exact ⟨i,Or.inl ⟨si,by omega⟩⟩
  have ko : Odd k := odd.elim (fun h => (Nat.odd_mul.mp h).1) (fun h => (Nat.odd_mul.mp h).1)
  by_cases many : 18≤k.primeFactorsList.length
  · obtain ⟨i,si,bi⟩ := large_multiplier_return k u v hk ko hu hv many
    rw [e] at bi
    exact ⟨i,Or.inl ⟨si,by omega⟩⟩
  obtain ⟨i,si,hi⟩ := transfer u v k hu hv cp (by omega) (by omega) ko (by omega) smooth
  let x := term (k*u) (k*v) i
  let y := term (k*u) (k*v) (i+1)
  change (∀ p ∈ (x+y).primeFactorsList, p ≤ 7) at si
  change 2*(x+y)≤k*(u+v) ∨ x.Coprime y ∧ x+y≤k*(u+v) at hi
  rcases hi with half|⟨cop,bound⟩
  · exact ⟨i,Or.inl ⟨si,by omega⟩⟩
  by_cases ly : x+y≤128
  · have bl : 2*(u+v)≤k*(u+v) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨i,Or.inl ⟨si,by omega⟩⟩
  obtain ⟨j,good,half⟩ := primitive x y (positive_term _ _ ha hb i) (positive_term _ _ ha hb (i+1))
    cop (by omega) si
  have f (t : ℕ) : term x y t = term (k*u) (k*v) (i+t) := shift _ _ i t
  rw [f,f] at good half
  refine ⟨i+j,Or.inl ⟨?_,?_⟩⟩
  · simpa only [Nat.add_assoc] using good
  · rw [Nat.add_assoc]
    omega

end OMA.R_oeis_a117339_R2_H2_R1_H1_R2
