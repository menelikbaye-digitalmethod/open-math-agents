import OMAStatements.S_oeis_a398604

/-!
Credit for the finite minimum certificates and the reduction goes to @i-qedaudit.
The mod-four normalization and prime-square representation follow @NOELOO6's
A398603 reduction. @Deldor14 identified the forced inert-prime step divisors
for A398604. The one-hit window controls the location of a surviving square.

The certificate proves the OEIS values for all lengths from 12 through 21.
Beyond length 21 it suffices to improve the unrestricted progression through
an exceptional square in each of the two cases below. A strict improvement
can lower the endpoint or preserve that endpoint and lower the step.
-/

namespace OMA.R_oeis_a398604_R1

open OMA.S_oeis_a398604

private theorem run_bit (b m d : ℕ) (l : List ℕ) (acc : ℕ)
    (ha : acc.testBit m = true)
    (h : ∀ i ∈ l, i*d ≤ m ∧ b.testBit (m-i*d) = true) :
    (l.foldl (fun a i => a &&& (b <<< (i*d))) acc).testBit m = true := by
  induction l generalizing acc with
  | nil => exact ha
  | cons i l ih =>
    apply ih
    · obtain ⟨hi,hit⟩ := h i (by simp)
      simp [Nat.testBit_and, Nat.testBit_shiftLeft, ha, hi, hit]
    · exact fun j hj => h j (List.mem_cons_of_mem i hj)

private theorem lower_from_bits {b e m : ℕ} (zero : b % 2^e = 0) (hit : b.testBit m = true) :
    e ≤ m := by
  by_contra! lt
  have eq := congrArg (fun x : ℕ => x.testBit m) zero
  simp [Nat.testBit_mod_two_pow, lt, hit] at eq

/- Every pair of coordinates contributing a norm at or below 2897 occurs within 0..53.
The two integers below are bounded membership certificates, checked on every coordinate pair.
Intersecting their shifts certifies the first possible endpoint for every step. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem bounded_minima (pos : Bool) (n m d : ℕ) (hn : 12 ≤ n) (hn' : n ≤ 21)
    (hd : 0 < d) (hm : m ≤ 2897)
    (ap : IsAP (if pos then SumTwoPosSq else SumTwoSq) n m d) :
    (if n = 12 then (if pos then 1445 else 961) else 1133 + 84*n) ≤ m ∧ 84 ≤ d := by
  let mask : Bool → ℕ := fun p => if p then 0x30521020426212436070626122132020504162634022502132136042023020434221522162727002404132432012226112134200426160415032406320434022726110422213126010736022422122016072024122524203504152232030426122522060603130424232526142616022126220034070522122516021424022427032524300112042527102032232406072234022424132436002706020530223522172416012520332506042626100036031026142521022126322414032626030516201026070632022524102516022627122426032520152137020406302432072504122434221522122626012006330534062023132414233404162306022526032034070726120532222406142435012426122136042325032436023422130716022424332424070522102526201526162412032106332534022625122416212126060537022522320436072624112526023426152236030524322536062507122434232526162524 else 0x30521020426212436070626122132020504162634022502132136042023020434221522162727002404132432012226112134200426160415032406320436022726110422213126010737022422122016072024122526203504152232030426122532060603130424232526142616022126220034070522132516021424022427032526300112042527102032233406072234022424132436002706020530223522172416012520332506042626100036031026142531022126322414032626030516201026070633022524102516022627122426032520152137020406302432072704122434221522132626012006330536062023132414233404162306022526032034070726130532222406142635012426122136042325032436023422130717022424332426070522102536201526162612032106332534022627122416213126060537022522330436072624112536023426152237030526322536062707132436233526172737
  let run (p : Bool) (k s : ℕ) :=
    (List.range k).foldl (fun a i => a &&& (mask p <<< (i*s))) (mask p)
  let endpoint (p : Bool) (k : ℕ) := if k=12 then (if p then 1445 else 961) else 1133+84*k
  have coords : ∀ (p : Bool) (x y : Fin 54), x.val^2+y.val^2 ≤ 2897 →
      (p = true → 0 < x.val ∧ 0 < y.val) →
      (mask p).testBit (x.val^2+y.val^2) = true := by decide
  have steps : ∀ (p : Bool) (j : Fin 264), 0 < j.val → j.val % 84 ≠ 0 →
      run p 12 j.val = 0 := by decide
  have minima : ∀ (p : Bool) (k : Fin 10) (j : Fin 3),
      run p (12+k.val) (84*(j.val+1)) % (1 <<< endpoint p (12+k.val)) = 0 := by decide
  have bit (i : ℕ) (hi : i < n) : (mask pos).testBit (m-i*d) = true := by
    have ok := (ap i hi).2
    obtain ⟨x,y,hxy,hpos⟩ :
        ∃ x y : ℕ, m-i*d=x^2+y^2 ∧ (pos=true → 0<x ∧ 0<y) := by
      cases pos with
      | false =>
        obtain ⟨x,y,e⟩ := ok
        exact ⟨x,y,e,by simp⟩
      | true =>
        obtain ⟨x,y,hx,hy,e⟩ := ok
        exact ⟨x,y,e,fun _ => ⟨hx,hy⟩⟩
    have total : x^2+y^2 ≤ 2897 := hxy ▸ le_trans (Nat.sub_le _ _) hm
    have cap (x y : ℕ) (h : x^2+y^2 ≤ 2897) : x < 54 := by
      by_contra! bad
      nlinarith [Nat.mul_self_le_mul_self bad]
    have cx := cap x y total
    have cy := cap y x (by simpa [Nat.add_comm] using total)
    rw [hxy]
    exact coords pos ⟨x,cx⟩ ⟨y,cy⟩ total hpos
  have hit (k : ℕ) (hk : k ≤ n) : (run pos k d).testBit m = true := by
    apply run_bit
    · simpa using bit 0 (by omega)
    · intro i hi
      have hin := lt_of_lt_of_le (List.mem_range.mp hi) hk
      exact ⟨(ap i hin).1,bit i hin⟩
  have hdsmall := (ap 11 (by omega)).1
  have hd264 : d < 264 := by omega
  have hd84 : d%84=0 := by
    by_contra h
    have zero := steps pos ⟨d,hd264⟩ hd h
    have bad := hit 12 hn
    rw [zero] at bad
    simp at bad
  have j : d/84-1 < 3 := by omega
  have k : n-12 < 10 := by omega
  have hzero := minima pos ⟨n-12,k⟩ ⟨d/84-1,j⟩
  change run pos (12+(n-12)) (84*(d/84-1+1)) % (1 <<< endpoint pos (12+(n-12))) = 0 at hzero
  rw [show 12+(n-12)=n by omega,show 84*(d/84-1+1)=d by omega] at hzero
  exact ⟨lower_from_bits (by simpa only [Nat.shiftLeft_eq, one_mul] using hzero) (hit n le_rfl),by omega⟩

private theorem witnesses (pos : Bool) (n : ℕ) (hn : 12 ≤ n) (hn' : n ≤ 21) :
    IsAP (if pos then SumTwoPosSq else SumTwoSq) n
      (if n = 12 then (if pos then 1445 else 961) else 1133+84*n) 84 := by
  by_cases h : n=12
  · subst n
    cases pos with
    | false =>
      let xy : List (ℕ × ℕ) := [(0,31),(6,29),(3,28),(15,22),(0,25),(10,21),
        (4,21),(7,18),(0,17),(3,14),(0,11),(1,6)]
      have cert : ∀ j : Fin 12, let p := xy.getD j.val (0,0)
          961-j.val*84=p.1^2+p.2^2 := by decide
      intro i hi
      refine ⟨by dsimp; omega, (xy.getD i (0,0)).1, (xy.getD i (0,0)).2, cert ⟨i,hi⟩⟩
    | true =>
      let xy : List (ℕ × ℕ) := [(1,38),(20,31),(11,34),(13,32),(22,25),(1,32),
        (10,29),(4,29),(17,22),(8,25),(11,22),(11,20)]
      have cert : ∀ j : Fin 12, let p := xy.getD j.val (0,0)
          0<p.1 ∧ 0<p.2 ∧ 1445-j.val*84=p.1^2+p.2^2 := by decide
      intro i hi
      refine ⟨by dsimp; omega, (xy.getD i (0,0)).1, (xy.getD i (0,0)).2, cert ⟨i,hi⟩⟩
  · rw [if_neg h]
    let xy : List (ℕ × ℕ) := [(16,31),(25,26),(4,37),(5,38),(23,32),(26,31),(11,40),
      (19,38),(17,40),(23,38),(11,44),(5,46),(4,47),(10,47),(32,37),(19,46),
      (25,44),(23,46),(5,52),(2,53),(31,44)]
    have cert : ∀ j : Fin 21, let p := xy.getD j.val (0,0)
        0<p.1 ∧ 0<p.2 ∧ 1217+84*j.val=p.1^2+p.2^2 := by decide
    intro i hi
    refine ⟨by omega, ?_⟩
    let j : Fin 21 := ⟨n-1-i,by omega⟩
    have c := cert j
    have e : 1133+84*n-i*84 = 1217+84*j.val := by dsimp [j]; omega
    rw [e]
    cases pos with
    | false => exact ⟨_,_,c.2.2⟩
    | true => exact ⟨_,_,c⟩

private theorem recover_minima (P : ℕ → Prop) {n e : ℕ} (hn : 1 < n)
    (hw : IsAP P n e 84)
    (hl : ∀ m d : ℕ, 0 < d → m ≤ e → IsAP P n m d → e ≤ m ∧ 84 ≤ d) :
    leastEnd P n = e ∧ gap P n = 84 := by
  let es : Set ℕ := {m | ∃ d : ℕ, 0 < d ∧ IsAP P n m d}
  have mem : e ∈ es := ⟨84,by decide,hw⟩
  have le1 : sInf es ≤ e := Nat.sInf_le mem
  obtain ⟨d,hd,ha⟩ := Nat.sInf_mem ⟨e,mem⟩
  have least : leastEnd P n = e := le_antisymm le1 (hl _ d hd le1 ha).1
  refine ⟨least,?_⟩
  rw [gap,if_neg (show ¬ n ≤ 1 by omega),least]
  let ds : Set ℕ := {d | 0 < d ∧ IsAP P n e d}
  have dm : 84 ∈ ds := ⟨by decide,hw⟩
  have chosen : sInf ds ∈ ds := Nat.sInf_mem ⟨84,dm⟩
  exact le_antisymm (Nat.sInf_le dm) (hl e (sInf ds) chosen.1 le_rfl chosen.2).2

/-- At lengths 12 through 21 the first admissible endpoint and the first
positive-coordinate endpoint are explicit. In both cases the least attaining
step is 84, even though the two endpoints at length 12 differ. -/
theorem finite_minima (n : ℕ) (hn : 12 ≤ n) (hn' : n ≤ 21) :
    (leastEnd SumTwoSq n = (if n=12 then 961 else 1133+84*n) ∧ a n = 84) ∧
    (leastEnd SumTwoPosSq n = (if n=12 then 1445 else 1133+84*n) ∧ b n = 84) := by
  have fix (p : Bool) :
      let P := if p then SumTwoPosSq else SumTwoSq
      let e : ℕ := if n=12 then (if p then 1445 else 961) else 1133+84*n
      leastEnd P n = e ∧ gap P n=84 := by
    dsimp only
    apply recover_minima _ (by omega) (witnesses p n hn hn')
    intro m d hd hme ap
    have hm : m ≤ 2897 := by cases p <;> by_cases h : n=12 <;> simp [h] at hme <;> omega
    exact bounded_minima p n m d hn hn' hd hm ap
  exact ⟨fix false,fix true⟩

private theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  rw [Nat.pow_mod]
  interval_cases x % 4 <;> decide

private theorem p1_mod_four {k : ℕ} (h : SumTwoSq k) : k % 4 ≠ 3 := by
  obtain ⟨x, y, rfl⟩ := h
  rw [Nat.add_mod]
  rcases sq_mod_four x with h | h <;> rcases sq_mod_four y with g | g <;> simp [h, g]

private theorem normal_residues {n m d : ℕ} (hn : 4 ≤ n) (hb : d*(n-1) ≤ m)
    (hp : ∀ i < n, SumTwoSq (m-d*i)) :
    d % 2 = 0 ∧ (m % 2 = 1 → d % 4 = 0) := by
  let a := m-d*3
  have hlen := (Nat.mul_le_mul_left d (show 3 ≤ n-1 by omega)).trans hb
  have forward (i : ℕ) (hi : i ≤ 3) : (a%4 + ((d%4)*(i%4))%4)%4 ≠ 3 := by
    have him := Nat.mul_le_mul_left d hi
    have eq : m-d*(3-i) = a+d*i := by dsimp [a]; rw [Nat.mul_sub]; omega
    have h := p1_mod_four (hp (3-i) (by omega))
    rw [eq, Nat.add_mod, Nat.mul_mod d i] at h
    exact h
  have table : ∀ a d : Fin 4,
      (∀ i : Fin 4, (a.val+(d.val*(i.val%4))%4)%4 ≠ 3) →
      d.val=0 ∨ (d.val=2 ∧ a.val%2=0) := by decide
  have g := table ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨d%4,Nat.mod_lt _ (by decide)⟩
    (fun i => forward i.val (by omega))
  change d%4=0 ∨ (d%4=2 ∧ (a%4)%2=0) at g
  dsimp [a] at g
  rcases g with e | ⟨e,f⟩ <;> omega

private theorem prime_not_square {p : ℕ} (hp : p.Prime) (b : ℕ) : b^2 ≠ p := by
  intro h
  have hd : b ∣ p := ⟨b, by simpa [pow_two] using h.symm⟩
  rcases (Nat.dvd_prime hp).1 hd with e | e
  · subst b
    have one : p = 1 := by simpa using h.symm
    exact hp.ne_one one
  · subst b
    nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]

private theorem good_prime_square {p t : ℕ} (hp : p.Prime) (hr : p%4=1)
    (ht : t ≠ 0) (hd : p ∣ t) : SumTwoPosSq (t^2) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ordered (a b : ℕ) (hab : b ≤ a) (hs : a^2+b^2=p) : SumTwoPosSq (t^2) := by
    have hb : 0 < b := by
      by_contra! z
      have e : b=0 := by omega
      exact prime_not_square hp a (by simpa [e] using hs)
    have hne : b ≠ a := by
      rintro rfl
      omega
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨s,rfl⟩ := hd
    have hc : 0 < c := by omega
    have hpos : 0 < s := by contrapose! ht; simp [show s=0 by omega]
    refine ⟨s*((2*b+c)*c), s*(2*(b+c)*b), by positivity, by positivity, ?_⟩
    rw [← hs]
    ring
  rcases le_total y x with hle | hle
  · exact ordered x y hle h
  · exact ordered y x hle (by simpa [Nat.add_comm] using h)

private theorem inert_sq {r a : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (h : SumTwoSq a) (hd : r ∣ a) : r^2 ∣ a := by
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨x,y,hxy⟩ := h
  have he := (Nat.eq_sq_add_sq_iff.mp ⟨x,y,hxy⟩) r
    (Nat.mem_primeFactors.mpr ⟨hr,hd,ha⟩) h₃
  rw [← Nat.factorization_def a hr] at he
  have h₁ := (hr.dvd_iff_one_le_factorization ha).mp hd
  apply (hr.pow_dvd_iff_le_factorization ha).mpr
  obtain ⟨k,hk⟩ := he
  omega

/-- An unforced inert prime has exactly one multiple along the progression.
Its index lies in the intersection of the first and last blocks of length r. -/
private theorem inert_window {n m d r : ℕ} (hr : r.Prime) (h₃ : r % 4 = 3)
    (hlen : r ≤ n) (hstep : ¬ r ∣ d) (hb : d*(n-1) ≤ m)
    (hnorm : ∀ i < n, SumTwoSq (m-d*i)) :
    ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-d*i ∧ ∀ j < n, (r ∣ m-d*j ↔ j=i) := by
  let : Fact r.Prime := ⟨hr⟩
  have hdu : (d : ZMod r) ≠ 0 := fun e => hstep ((ZMod.natCast_eq_zero_iff d r).mp e)
  let z : ZMod r := (m : ZMod r) / (d : ZMod r)
  let i := z.val
  have hir : i < r := ZMod.val_lt z
  have bound (j : ℕ) (hj : j < n) : d*j ≤ m :=
    (Nat.mul_le_mul_left d (show j ≤ n-1 by omega)).trans hb
  have cast_i : (d : ZMod r)*(i : ZMod r) = (m : ZMod r) := by
    change (d : ZMod r)*(z.val : ZMod r) = _
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    field_simp
  have hdiv (j : ℕ) (hj : j < n) :
      r ∣ m - d*j ↔ (d : ZMod r)*(j : ZMod r) = (m : ZMod r) := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (bound _ hj), Nat.cast_mul, sub_eq_zero]
    exact eq_comm
  have hin : i < n := lt_of_lt_of_le hir hlen
  have divi := (hdiv i hin).mpr cast_i
  have sqi := inert_sq hr h₃ (hnorm i hin) divi
  have short : n ≤ i+r := by
    by_contra! h
    have e : m-d*i = (m-d*(i+r))+d*r := by
      have hj := bound (i+r) h
      rw [Nat.mul_add] at hj ⊢
      omega
    have divj : r ∣ m-d*(i+r) := (Nat.dvd_add_iff_left (Nat.dvd_mul_left r d)).mpr (e ▸ divi)
    have sqj := inert_sq hr h₃ (hnorm (i+r) h) divj
    have prod := (Nat.dvd_add_iff_right sqj).mpr (e ▸ sqi)
    rw [pow_two] at prod
    exact hstep ((Nat.mul_dvd_mul_iff_right hr.pos).mp prod)
  refine ⟨i,hir,by omega,sqi,?_⟩
  intro j hj
  refine ⟨fun h => ?_, fun h => h ▸ divi⟩
  have equal := (hdiv j hj).mp h
  have eqcast := mul_left_cancel₀ hdu (equal.trans cast_i.symm)
  have eqmod := (ZMod.natCast_eq_natCast_iff j i r).mp eqcast
  change j%r = i%r at eqmod
  rw [Nat.mod_eq_of_lt hir] at eqmod
  by_cases hjr : j < r
  · simpa [Nat.mod_eq_of_lt hjr] using eqmod
  · have hq : 1 ≤ j/r := (Nat.one_le_div_iff hr.pos).mpr (by omega)
    have hmul := Nat.le_mul_of_pos_right r hq
    have hrec := Nat.mod_add_div j r
    omega


private theorem halve_norm {k : ℕ} (h : SumTwoSq (2*k)) : SumTwoSq k := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₃
  obtain ⟨hp',_,hk⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp'⟩
  have hmem := Nat.primeFactors_mono (Nat.dvd_mul_left k 2) (mul_ne_zero (by decide) hk) hp
  have he := (Nat.eq_sq_add_sq_iff.mp h) p hmem h₃
  have nd : ¬ p ∣ 2 := by
    intro hp2
    rcases (Nat.dvd_prime Nat.prime_two).mp hp2 with e | e <;> omega
  rwa [padicValNat.mul (by decide) hk, padicValNat.eq_zero_of_not_dvd nd, zero_add] at he

private theorem cancel_sq_norm {r k : ℕ} (hr : r ≠ 0) (h : SumTwoSq (r^2*k)) : SumTwoSq k := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp h₃
  obtain ⟨hp',_,hk⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp'⟩
  have hr₂ := pow_ne_zero 2 hr
  have hmem := Nat.primeFactors_mono (Nat.dvd_mul_left k (r^2)) (mul_ne_zero hr₂ hk) hp
  have he := Nat.eq_sq_add_sq_iff.mp h p hmem h₃
  rw [padicValNat.mul hr₂ hk,padicValNat.pow] at he
  obtain ⟨v,hv⟩ := he
  exact ⟨(padicValNat p k)/2,by omega⟩

private theorem shrink_inert {n m d p : ℕ} (hn : 1<n) (hd : 0<d) (ap : IsAP SumTwoSq n m d)
    (hp : p.Prime) (h₃ : p%4=3) (hpm : p ∣ m) (hpd : p ∣ d) :
    ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧ M < m := by
  have sqm := inert_sq hp h₃ (by simpa using (ap 0 (by omega)).2) hpm
  have sq1 := inert_sq hp h₃ (by simpa using (ap 1 hn).2) (Nat.dvd_sub hpm hpd)
  have dle : d ≤ m := by simpa using (ap 1 hn).1
  have sqd : p^2 ∣ d := (Nat.dvd_add_iff_right sq1).mpr ((Nat.sub_add_cancel dle).symm ▸ sqm)
  obtain ⟨M,hM⟩ := sqm
  obtain ⟨D,hD⟩ := sqd
  have pspos := pow_pos hp.pos 2
  have Mpos : 0 < M := Nat.pos_of_mul_pos_left (hM ▸ (lt_of_lt_of_le hd dle))
  have psbig : 1 < p^2 := by nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]
  refine ⟨M,D,Nat.pos_of_mul_pos_left (hD ▸ hd),?_,?_⟩
  · intro i hi
    obtain ⟨bnd,term⟩ := ap i hi
    have scale : i*d=p^2*(i*D) := by rw [hD]; ring
    rw [scale,hM] at bnd term
    exact ⟨Nat.le_of_mul_le_mul_left bnd pspos,cancel_sq_norm hp.ne_zero (by rwa [Nat.mul_sub])⟩
  · rw [hM]
    simpa using Nat.mul_lt_mul_of_pos_right psbig Mpos

/-- For progressions beginning at one, find an unrestricted progression of the same
length with a smaller endpoint, or an equal endpoint and a smaller positive step. -/
def H1 : Prop := ∀ n d : ℕ, 22 ≤ n → 0 < d → 4 ∣ d →
    (∀ r : ℕ, r.Prime → r%4=3 → 2*r ≤ n → r ∣ d) →
    IsAP SumTwoSq n (1+(n-1)*d) d →
    ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧
      (M < 1+(n-1)*d ∨ (M = 1+(n-1)*d ∧ D < d))

/-- For a marked square with root greater than one, only primitive progressions
with the indicated prime factors and unique central multiples require a competitor. -/
def H2 : Prop := ∀ n m d t a : ℕ, 22 ≤ n → 0 < d → 4 ∣ d → m%2=1 →
    IsAP SumTwoSq n m d → a < n → m-a*d=t^2 → 1 < t → ¬ SumTwoPosSq (t^2) →
    (∀ p : ℕ, p.Prime → p ∣ t → p%4=3 ∧ ¬ p ∣ d ∧ a < p ∧ n-p ≤ a) →
    (∀ r : ℕ, r.Prime → r%4=3 → r ≤ n → ¬ r ∣ d →
      ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-i*d ∧ ∀ j < n, (r ∣ m-j*d ↔ j=i)) →
    ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧ (M < m ∨ (M = m ∧ D < d))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a398604.main := by
  intro one primitive
  have positive_of_minimal {n m d : ℕ}
      (hn : 22 ≤ n) (hd : 0 < d) (ap : IsAP SumTwoSq n m d)
      (minimal : ¬ ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧ (M < m ∨ (M=m ∧ D<d))) :
      IsAP SumTwoPosSq n m d := by
    have len : n-1 < n := by omega
    have hb : d*(n-1) ≤ m := by simpa [Nat.mul_comm] using (ap (n-1) len).1
    have norm (i : ℕ) (hi : i < n) : SumTwoSq (m-d*i) := by
      simpa [Nat.mul_comm] using (ap i hi).2
    have residues := normal_residues (by omega : 4 ≤ n) hb norm
    have dle : d ≤ m := by simpa using (ap 1 (by omega)).1
    have odd : m%2=1 := by
      by_contra! h
      let M := m/2
      let D := d/2
      have hm : m=2*M := by dsimp [M]; omega
      have de : d=2*D := by dsimp [D]; omega
      apply minimal
      refine ⟨M,D,by omega,?_,Or.inl (by omega)⟩
      intro i hi
      obtain ⟨bnd,hp⟩ := ap i hi
      have scale : i*d=2*(i*D) := by rw [de]; ring
      rw [scale,hm] at bnd hp
      exact ⟨by omega,halve_norm (by rwa [Nat.mul_sub])⟩
    have four : 4 ∣ d := Nat.dvd_of_mod_eq_zero (residues.2 odd)
    have window (r : ℕ) (hr : r.Prime) (h₃ : r%4=3) (hlen : r≤n) (hs : ¬ r ∣ d) :
        ∃ i < r, n-r ≤ i ∧ r^2 ∣ m-i*d ∧ ∀ j < n, (r ∣ m-j*d ↔ j=i) := by
      simpa only [Nat.mul_comm d] using inert_window hr h₃ hlen hs hb norm
    intro a ha
    obtain ⟨bnd,hp⟩ := ap a ha
    refine ⟨bnd,?_⟩
    by_contra bad
    obtain ⟨x,y,hxy⟩ := hp
    obtain ⟨t,hsq⟩ : ∃ t : ℕ, m-a*d=t^2 := by
      by_cases hx : x=0
      · exact ⟨y,by simpa [hx] using hxy⟩
      by_cases hy : y=0
      · exact ⟨x,by simpa [hy] using hxy⟩
      exact (bad ⟨x,y,Nat.pos_of_ne_zero hx,Nat.pos_of_ne_zero hy,hxy⟩).elim
    have bad_sq : ¬ SumTwoPosSq (t^2) := hsq ▸ bad
    have end_eq : m=t^2+a*d := by rw [←hsq,Nat.sub_add_cancel bnd]
    have no_two : ¬ 2 ∣ t := by
      intro ht
      have e : 2 ∣ m := end_eq ▸ dvd_add
        (dvd_trans ht (dvd_pow_self t (by decide : 2 ≠ 0)))
        (dvd_mul_of_dvd_right (dvd_trans (by decide : 2 ∣ 4) four) a)
      have := Nat.dvd_iff_mod_eq_zero.mp e
      omega
    have tpos : t ≠ 0 := fun e => no_two (by simp [e])
    by_cases h1 : t=1
    · have dd := Nat.le_of_dvd hd four
      have endpoint : m = 1+a*d := by simpa [h1] using end_eq
      have last : a = n-1 := by
        by_contra! h
        have up := Nat.mul_le_mul_right d (show a+1 ≤ n-1 by omega)
        rw [Nat.add_mul,Nat.one_mul] at up
        have b := (ap (n-1) len).1
        omega
      rw [last] at endpoint
      have forced (r : ℕ) (hr : r.Prime) (h₃ : r%4=3) (hnr : 2*r ≤ n) : r ∣ d := by
        by_contra h
        obtain ⟨i,hi,hlo,_⟩ := window r hr h₃ (by omega) h
        omega
      exact minimal (endpoint ▸ one n d hn hd four forced (endpoint ▸ ap))
    · apply minimal
      apply primitive n m d t a hn hd four odd ap ha hsq (by omega) bad_sq _ window
      intro p pp pt
      have p₃ : p%4=3 := by
        have hodd := pp.eq_two_or_odd.resolve_left (fun e => no_two (e ▸ pt))
        have ne : p%4≠1 := fun h => bad_sq (good_prime_square pp h tpos pt)
        omega
      have notstep : ¬ p ∣ d := by
        intro pd
        have pm : p ∣ m := end_eq ▸ dvd_add
          (dvd_trans pt (dvd_pow_self t (by decide : 2 ≠ 0))) (dvd_mul_of_dvd_right pd a)
        obtain ⟨M,D,hD,hAP,less⟩ := shrink_inert (by omega) hd ap pp p₃ pm pd
        exact minimal ⟨M,D,hD,hAP,Or.inl less⟩
      refine ⟨p₃,notstep,?_⟩
      by_cases plen : p ≤ n
      · obtain ⟨i,hi,hlo,_,only⟩ := window p pp p₃ plen notstep
        have hdiv : p ∣ m-a*d := hsq ▸ dvd_trans pt (dvd_pow_self t (by decide : 2 ≠ 0))
        have eq := (only a ha).mp hdiv
        omega
      · omega

  have transfer_minimum {n : ℕ} (hn : 22 ≤ n) :
      a n = b n := by
    classical
    let ends (P : ℕ → Prop) : Set ℕ := {m | ∃ d : ℕ, 0 < d ∧ IsAP P n m d}
    let steps (P : ℕ → Prop) (e : ℕ) : Set ℕ := {d | 0 < d ∧ IsAP P n e d}
    have forget {m d : ℕ} (h : IsAP SumTwoPosSq n m d) : IsAP SumTwoSq n m d := by
      intro i hi
      obtain ⟨bd,x,y,_,_,eq⟩ := h i hi
      exact ⟨bd,x,y,eq⟩
    have incl : ends SumTwoPosSq ⊆ ends SumTwoSq := by
      rintro m ⟨d,hd,ap⟩
      exact ⟨d,hd,forget ap⟩
    have gap_eq (P : ℕ → Prop) : gap P n = sInf (steps P (sInf (ends P))) := by
      rw [gap,if_neg (by omega : ¬ n≤1)]
      rfl
    by_cases nonempty : (ends SumTwoSq).Nonempty
    · let e := sInf (ends SumTwoSq)
      obtain ⟨v,hv,hap⟩ := Nat.sInf_mem nonempty
      let d := sInf (steps SumTwoSq e)
      have has : (steps SumTwoSq e).Nonempty := ⟨v,hv,hap⟩
      obtain ⟨hd,ap⟩ := Nat.sInf_mem has
      change 0 < d at hd
      change IsAP SumTwoSq n e d at ap
      have minimal : ¬ ∃ M D : ℕ, 0 < D ∧ IsAP SumTwoSq n M D ∧ (M < e ∨ (M=e ∧ D<d)) := by
        rintro ⟨M,D,hD,hAP,less | ⟨rfl,less⟩⟩
        · have lower : e ≤ M := Nat.sInf_le (show M ∈ ends SumTwoSq from ⟨D,hD,hAP⟩)
          omega
        · have lower : d ≤ D := Nat.sInf_le (show D ∈ steps SumTwoSq e from ⟨hD,hAP⟩)
          omega
      have good := positive_of_minimal hn hd ap minimal
      have mem : e ∈ ends SumTwoPosSq := ⟨d,hd,good⟩
      have same_end : sInf (ends SumTwoPosSq) = e := le_antisymm (Nat.sInf_le mem)
        (Nat.sInf_le (incl (Nat.sInf_mem ⟨e,mem⟩)))
      change gap SumTwoSq n = gap SumTwoPosSq n
      rw [gap_eq,gap_eq,same_end]
      change d = sInf (steps SumTwoPosSq e)
      have dm : d ∈ steps SumTwoPosSq e := ⟨hd,good⟩
      obtain ⟨hp,hpp⟩ := Nat.sInf_mem ⟨d,dm⟩
      exact le_antisymm (Nat.sInf_le (show sInf (steps SumTwoPosSq e) ∈ steps SumTwoSq e
        from ⟨hp,forget hpp⟩)) (Nat.sInf_le dm)
    · have hzero (P : ℕ → Prop) (h : ¬ (ends P).Nonempty) : gap P n=0 := by
        rw [gap_eq]
        have empty : steps P (sInf (ends P)) = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro d ⟨hd,ap⟩
          exact h ⟨_,d,hd,ap⟩
        simp [empty]
      exact (hzero SumTwoSq nonempty).trans
        (hzero SumTwoPosSq (fun h => nonempty (h.mono incl))).symm
  intro n hn
  by_cases h : n ≤ 21
  · have f := finite_minima n hn h
    exact f.1.2.trans f.2.2.symm
  · exact transfer_minimum (by omega)

end OMA.R_oeis_a398604_R1
