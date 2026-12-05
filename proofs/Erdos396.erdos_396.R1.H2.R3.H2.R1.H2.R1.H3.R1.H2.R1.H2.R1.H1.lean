import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-!
# Prime cutoffs for polynomial windows in Erdős 396

For each fixed window length, polynomial degree, and positive error tolerance,
one exponent D works in every sufficiently long interval of N parameters.
Primes with p^D ≤ N cause at most the specified proportion of parameters to fail.
The conclusion applies to every coefficient divisible by the degree.
The general polynomial result is `OMA.PolynomialDigits.uniform_power_density`.
For linear families, `all_repeated_density` also controls repeated prime
factors of every size. The explicit integer thresholds in `finite_window`
make the joint estimate usable for a single interval.

Antal Balog and Trevor D. Wooley, *On strings of consecutive integers with no
large prime factors* (1998), supplied the smooth polynomial families.
The project's earlier formalization by @sobrien032 provides the aligned-window
context. The local distribution and the estimates over squared intervals are
proved below. Larger primes are the outstanding part of this approach.
-/

/- On a unit residue class, a power map having unit derivative preserves
all higher residue blocks. This applies to the polynomial endpoints A*t^R
in the Balog–Wooley construction for the consecutive-factor problem.
The aligned polynomial family was previously formalized by @sobrien032.
The uniform cofactor bounds here are by @epowell40. -/
namespace OMA.PolynomialDigits

theorem power_isometry {p A R x y : ℕ} (prime : p.Prime) (odd : Odd p)
    (unitA : ¬p∣A) (unitR : ¬p∣R) (unitY : ¬p∣y) (same : x≡y [MOD p]) (h : ℕ) :
    A*x^R ≡ A*y^R [MOD p^h] ↔ x≡y [MOD p^h] := by
  refine ⟨fun congr => ?_,fun eq => (eq.pow R).mul_left A⟩
  have cop := (prime.coprime_iff_not_dvd.mpr unitA).pow_left h
  have powers := Nat.ModEq.cancel_left_of_coprime cop congr
  have lv := Int.emultiplicity_pow_sub_pow prime odd (Nat.modEq_iff_dvd.mp same)
    (by exact_mod_cast unitY) R
  rw [emultiplicity_eq_zero.mpr unitR,add_zero] at lv
  apply Nat.modEq_iff_dvd.mpr
  have div := Nat.modEq_iff_dvd.mp powers
  push_cast at div ⊢
  rw [pow_dvd_iff_le_emultiplicity] at div ⊢
  rwa [←lv]

def word (A R p c h : ℕ) (hp : 0<p) (j : Fin (p^h)) : Fin (p^h) :=
  ⟨(A*(c+p*j.val)^R/p)%(p^h),Nat.mod_lt _ (pow_pos hp _)⟩

theorem word_bijective {A R p c : ℕ} (prime : p.Prime) (odd : Odd p)
    (uA : ¬p∣A) (uR : ¬p∣R) (uc : ¬p∣c) (h : ℕ) :
    Function.Bijective (word A R p c h prime.pos) := by
  apply Finite.injective_iff_bijective.mp
  intro i j heq
  let x := c+p*i.val
  let y := c+p*j.val
  have xmod : x%p=c%p := by simp [x]
  have ymod : y%p=c%p := by simp [y]
  have same : x≡y [MOD p] := xmod.trans ymod.symm
  have uy : ¬p∣y := by
    intro hd
    have z := (Nat.mod_eq_zero_of_dvd hd).symm.trans ymod
    exact uc (Nat.dvd_iff_mod_eq_zero.mpr z.symm)
  have high : (A*x^R/p)%(p^h)=(A*y^R/p)%(p^h) := congrArg Fin.val heq
  have low := (same.pow R).mul_left A
  have pair : A*x^R ≡ A*y^R [MOD p^(h+1)] := by
    change (A*x^R)%(p^(h+1))=(A*y^R)%(p^(h+1))
    rw [pow_succ',Nat.mod_mul,Nat.mod_mul,high,show (A*x^R)%p=(A*y^R)%p from low]
  have equal := (power_isometry prime odd uA uR uy same (h+1)).mp pair
  have translated := Nat.ModEq.add_left_cancel' c equal
  rw [pow_succ'] at translated
  have ij := Nat.ModEq.mul_left_cancel' prime.pos.ne' translated
  exact Fin.ext (ij.eq_of_lt_of_lt i.isLt j.isLt)

theorem count_words {A R p c : ℕ} (prime : p.Prime) (odd : Odd p)
    (uA : ¬p∣A) (uR : ¬p∣R) (uc : ¬p∣c) (h : ℕ)
    (S : Finset (Fin (p^h))) :
    (Finset.univ.filter (fun j => word A R p c h prime.pos j ∈ S)).card = S.card := by
  classical
  let f := word A R p c h prime.pos
  have bij := word_bijective prime odd uA uR uc h
  apply Finset.card_bij (fun x _ => f x)
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · intro x _ y _ eq
    exact bij.1 eq
  · intro y hy
    obtain ⟨x,eq⟩ := bij.2 y
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ hy⟩,eq⟩

open Finset

theorem count_nat_words {A R p c : ℕ} (prime : p.Prime) (odd : Odd p)
    (uA : ¬p∣A) (uR : ¬p∣R) (uc : ¬p∣c) (h : ℕ)
    (S : Finset ℕ) (sub : S⊆range (p^h)) :
    ((range (p^h)).filter (fun j => (A*(c+p*j)^R/p)%(p^h) ∈ S)).card = S.card := by
  have bij := word_bijective prime odd uA uR uc h
  apply card_bij (fun j _ => (A*(c+p*j)^R/p)%(p^h))
  · intro j hj
    exact (mem_filter.mp hj).2
  · intro i hi j hj eq
    let ii : Fin (p^h) := ⟨i,mem_range.mp (mem_filter.mp hi).1⟩
    let jj : Fin (p^h) := ⟨j,mem_range.mp (mem_filter.mp hj).1⟩
    exact congrArg Fin.val (bij.1 (Fin.ext eq : word A R p c h prime.pos ii=word A R p c h prime.pos jj))
  · intro y hy
    obtain ⟨x,eq⟩ := bij.2 (⟨y,mem_range.mp (sub hy)⟩ : Fin (p^h))
    have value := congrArg Fin.val eq
    change (A*(c+p*x.val)^R/p)%(p^h)=y at value
    exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr x.isLt,value ▸ hy⟩,value⟩

theorem radix_card (p M : ℕ) (hp : 0<p) (I S : Finset ℕ) (Li : I⊆range p) (Ls : S⊆range M) :
    ((range (p*M)).filter (fun w => w%p ∈ I ∧ w/p ∈ S)).card = I.card*S.card := by
  rw [←card_product]
  apply card_bij (fun w _ => (w%p,w/p))
  · intro w hw
    exact mem_product.mpr (mem_filter.mp hw).2
  · intro u _ v _ eq
    have a := congrArg Prod.fst eq
    have b := congrArg Prod.snd eq
    dsimp only at a b
    calc
      u = u%p+p*(u/p) := (Nat.mod_add_div _ _).symm
      _ = v%p+p*(v/p) := by rw [a,b]
      _ = v := Nat.mod_add_div _ _
  · rintro ⟨i,z⟩ h
    obtain ⟨hi,hz⟩ := mem_product.mp h
    have small := mem_range.mp (Li hi)
    have fit := Nat.mul_le_mul_left p (show z+1≤M from mem_range.mp (Ls hz))
    rw [Nat.mul_succ] at fit
    have m : (i+p*z)%p=i := by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
    have d : (i+p*z)/p=z := by simp [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt small]
    exact ⟨i+p*z,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa [m,d] using And.intro hi hz⟩,
      Prod.ext m d⟩

/-- `box` contains the words whose digits are all in the initial `b` symbols. -/
def box (p b : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | h+1 => (range (p*p^h)).filter (fun w => w%p∈range b ∧ w/p∈box p b h)

theorem box_subset (p b h : ℕ) : box p b h⊆range (p^h) := by
  cases h with
  | zero => simp [box]
  | succ h => simpa only [box,pow_succ'] using
      (filter_subset (fun w => w%p∈range b ∧ w/p∈box p b h) (range (p*p^h)))

theorem box_card (p b h : ℕ) (hp : 0<p) (hb : b≤p) : (box p b h).card=b^h := by
  induction h with
  | zero => simp [box]
  | succ h ih =>
    rw [box,radix_card p (p^h) hp (range b) (box p b h) (range_mono hb) (box_subset _ _ _),
      card_range,ih,pow_succ']

theorem box_digits (p b h w : ℕ) (hp : 0<p) :
    w∈box p b h ↔ w<p^h ∧ ∀ j<h, w/p^j%p<b := by
  induction h generalizing w with
  | zero => simp [box,Nat.lt_one_iff]
  | succ h ih =>
    simp only [box,mem_filter,mem_range,ih,pow_succ' p h]
    constructor
    · rintro ⟨hw,hu,_,tail⟩
      refine ⟨hw,?_⟩
      intro j hj
      cases j with
      | zero => simpa using hu
      | succ j => simpa only [pow_succ',←Nat.div_div_eq_div_mul] using tail j (by omega)
    · rintro ⟨hw,all⟩
      refine ⟨hw,by simpa using all 0 (by omega),?_,?_⟩
      · exact (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [mul_comm] using hw)
      · intro j hj
        simpa only [pow_succ',←Nat.div_div_eq_div_mul] using all (j+1) (by omega)

/-- Conditional on a unit parameter class modulo `p`, the number of complete
higher blocks having all digits below `b` is exactly `b^h`. -/
def goodWords (p b h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | m+1 => (range (p^h*p^(h*m))).filter (fun w =>
      w%p^h∈(range (p^h) \ box p b h) ∧ w/p^h∈goodWords p b h m)

theorem good_subset (p b h m : ℕ) : goodWords p b h m⊆range (p^(h*m)) := by
  cases m with
  | zero => simp [goodWords]
  | succ m =>
    rw [Nat.mul_succ,pow_add,mul_comm]
    exact filter_subset _ _

theorem good_card (p b h m : ℕ) (hp : 0<p) (hb : b≤p) :
    (goodWords p b h m).card=(p^h-b^h)^m := by
  induction m with
  | zero => simp [goodWords]
  | succ m ih =>
    rw [goodWords,radix_card _ _ (pow_pos hp _) _ _ sdiff_subset (good_subset _ _ _ _),
      card_sdiff_of_subset (box_subset p b h),card_range,box_card p b h hp hb,ih,pow_succ']

theorem good_count_parameters {A R p c : ℕ} (prime : p.Prime) (odd : Odd p)
    (uA : ¬p∣A) (uR : ¬p∣R) (uc : ¬p∣c) (b h m : ℕ) (hb : b≤p) :
    ((range (p^(h*m))).filter (fun j =>
      (A*(c+p*j)^R/p)%(p^(h*m))∈goodWords p b h m)).card = (p^h-b^h)^m := by
  rw [count_nat_words prime odd uA uR uc _ _ (good_subset _ _ _ _),
    good_card _ _ _ _ prime.pos hb]

/-- Count high digits among a prescribed number of positions, including leading zeros. -/
def high (p b w H : ℕ) : ℕ := ∑i∈range H, if b≤w/p^i%p then 1 else 0

theorem high_join (p b w h k : ℕ) : high p b w (h+k) = high p b w h+high p b (w/p^h) k := by
  unfold high
  rw [sum_range_add]
  simp only [pow_add,←Nat.div_div_eq_div_mul]

theorem small_digits_mod {p : ℕ} (hp : 0<p) (w h i : ℕ) (hi : i<h) :
    w%p^h/p^i%p=w/p^i%p := by
  obtain ⟨z,eq⟩ : ∃ z, h=i+(1+z) := ⟨h-i-1,by omega⟩
  rw [eq,pow_add,Nat.mod_mul_right_div_self,pow_add,pow_one,Nat.mod_mul_right_mod]

theorem box_iff_zero_high {p b : ℕ} (hp : 0<p) (w h : ℕ) :
    w%p^h∈box p b h ↔ high p b w h=0 := by
  rw [box_digits p b h _ hp]
  simp only [Nat.mod_lt _ (pow_pos hp _),true_and,high,Finset.sum_eq_zero_iff,
    mem_range,ite_eq_right_iff,one_ne_zero,imp_false,not_le]
  exact forall_congr' (fun i => forall_congr' (fun lt => by rw [small_digits_mod hp _ _ _ lt]))

theorem good_high {p b h m w : ℕ} (hp : 0<p) (mem : w∈goodWords p b h m) :
    m≤high p b w (h*m) := by
  induction m generalizing w with
  | zero => omega
  | succ m ih =>
    obtain ⟨_,one,others⟩ := mem_filter.mp mem
    have good : high p b w h≠0 := fun z =>
      (mem_sdiff.mp one).2 ((box_iff_zero_high hp w h).mpr z)
    have prev := ih others
    rw [Nat.mul_succ,Nat.add_comm (h*m),high_join]
    omega

private def countHigh (p n : ℕ) : ℕ :=
  ((Ico 1 (Nat.log p n + 2)).filter fun j => p ≤ 2 * (n / p^(j-1) % p)).card

private lemma count_range (p n : ℕ) : countHigh p n =
    ∑ j ∈ range (Nat.log p n + 1), if p ≤ 2 * (n / p^j % p) then 1 else 0 := by
  unfold countHigh
  let P := fun j : ℕ => p ≤ 2 * (n / p^(j-1) % p)
  have hb := Finset.sum_boole (R := ℕ) P (Ico 1 (Nat.log p n+2))
  simp only [Nat.cast_id] at hb
  change ((Ico 1 (Nat.log p n+2)).filter P).card = _
  rw [← hb, Finset.sum_Ico_eq_sum_range]
  dsimp [P]
  simp [Nat.add_comm 1]

private lemma count_step {p m i : ℕ} (hp : p.Prime) (hm : 0 < m) (hi : i < p) :
    countHigh p (p*m+i) = countHigh p m + (if p ≤ 2*i then 1 else 0) := by
  have hdiv : (p*m+i)/p = m := by rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
  have hle : p ≤ p*m+i := by nlinarith [Nat.mul_le_mul_left p hm]
  have hlog := Nat.log_of_one_lt_of_le hp.one_lt hle
  rw [hdiv] at hlog
  rw [count_range, count_range, hlog, Finset.sum_range_succ']
  simp only [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]

private lemma count_scale {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (w : ℕ) :
    countHigh p (p^w*m) = countHigh p m := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [pow_succ', mul_assoc]
    have h := count_step (p := p) (m := p^w*m) (i := 0) hp (Nat.mul_pos (pow_pos hp.pos _) hm) hp.pos
    simpa [hp.pos.ne', Nat.not_le_of_lt hp.pos, ih] using h


theorem high_mod {p : ℕ} (hp : 0<p) (b u H : ℕ) :
    high p b (u%p^H) H=high p b u H := by
  unfold high
  apply sum_congr rfl
  intro i hi
  rw [small_digits_mod hp _ _ _ (mem_range.mp hi)]

theorem high_le_all {p : ℕ} (hp : p.Prime) (u H : ℕ) :
    high p ((p+1)/2) u H ≤ countHigh p u := by
  unfold high countHigh
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  apply Finset.card_le_card_of_injOn (fun i : ℕ => i+1)
  · intro i hi
    have hd := (mem_filter.mp hi).2
    have hp0 := hp.pos
    have ge : 1≤u/p^i%p := by omega
    have du : 0<u/p^i := ge.trans (Nat.mod_le _ _)
    have idx := Nat.le_log_of_pow_le hp.one_lt (Nat.div_pos_iff.mp du).2
    apply mem_filter.mpr
    change i+1∈Ico 1 (Nat.log p u+2) ∧ _
    refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    simp only [Nat.add_sub_cancel]
    omega
  · intro i _ j _ eq
    exact Nat.add_right_cancel eq

/-- High digits in disjoint blocks pay the full multiplicity of the window
term. The excluded word 0 modulo p^m is the only valuation restriction. -/
theorem carry_from_word {p u h m : ℕ} (hp : p.Prime)
    (good : u%p^(h*m)∈goodWords p ((p+1)/2) h m)
    (small : ¬ p^m∣u) :
    let v := padicValNat p (p*u)
    v ≤ countHigh p (p*u/p^v) := by
  have hu : u≠0 := by rintro rfl; exact small (dvd_zero _)
  letI : Fact p.Prime := ⟨hp⟩
  let w := padicValNat p u
  have hval : padicValNat p (p*u) = w+1 := by
    rw [padicValNat.mul hp.pos.ne' hu,padicValNat_self,Nat.add_comm]
  have wlt : w < m := by
    by_contra! nope
    exact small ((pow_dvd_pow p nope).trans (pow_padicValNat_dvd : p^w∣u))
  let z := u / p^w
  have recover : p^w*z=u := Nat.mul_div_cancel' (pow_padicValNat_dvd : p^w∣u)
  have hz : 0<z := by
    apply Nat.pos_of_ne_zero
    intro z0
    rw [z0,mul_zero] at recover
    exact hu recover.symm
  have drop : p*u/p^(w+1)=z := by
    conv_lhs => rw [←recover,pow_succ',←Nat.mul_assoc]
    exact Nat.mul_div_cancel_left z (Nat.mul_pos hp.pos (pow_pos hp.pos w))
  have hits := good_high hp.pos good
  rw [high_mod hp.pos] at hits
  have enough := hits.trans (high_le_all hp u (h*m))
  have eq : countHigh p u=countHigh p z := by
    conv_lhs => rw [←recover]
    exact count_scale hp hz w
  dsimp only
  rw [hval,drop,←eq]
  omega

/-- Local version of the cofactor test for a window term X-d, with X≡d
mod p, 0<d<p, and the polynomial endpoint X chosen elsewhere. -/
theorem window_from_word {p X d h m : ℕ} (hp : p.Prime) (hd : 0<d)
    (hdp : d<p) (hit : X%p=d)
    (good : X/p%p^(h*m)∈goodWords p ((p+1)/2) h m) (small : ¬p^m∣X/p) :
    let v := padicValNat p ((X-1)-(d-1))
    let z := ((X-1)-(d-1))/p^v
    v ≤ ((Ico 1 (Nat.log p z+2)).filter fun j => p≤2*(z/p^(j-1)%p)).card+
      (if p≤2*(d-1) then 1 else 0) := by
  have ar := Nat.mod_add_div X p
  rw [hit] at ar
  have eq : (X-1)-(d-1)=p*(X/p) := by omega
  dsimp only
  rw [eq]
  exact (carry_from_word hp good small).trans (Nat.le_add_right _ _)

theorem multiples_in_word {p H m : ℕ} (hp : 0<p) (size : m≤H) :
    ((range (p^H)).filter (fun w => p^m∣w)).card = p^(H-m) := by
  have prod : p^(H-m)*p^m=p^H := by rw [←pow_add,Nat.sub_add_cancel size]
  rw [←card_range (p^(H-m))]
  apply card_bij (fun w _ => w/p^m)
  · intro w hw
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul (pow_pos hp m)).mpr (prod ▸ mem_range.mp (mem_filter.mp hw).1)
  · intro a ha b hb eq
    calc
      a = (a/p^m)*p^m := (Nat.div_mul_cancel (mem_filter.mp ha).2).symm
      _ = (b/p^m)*p^m := by rw [eq]
      _ = b := Nat.div_mul_cancel (mem_filter.mp hb).2
  · intro t ht
    have lim := Nat.mul_lt_mul_of_pos_right (mem_range.mp ht) (pow_pos hp m)
    rw [prod] at lim
    exact ⟨t*p^m,mem_filter.mpr ⟨mem_range.mpr lim,dvd_mul_left _ _⟩,
      Nat.mul_div_cancel t (pow_pos hp m)⟩

/-- The exact local test that appears in the project's length-k window. -/
def windowPass (p X d : ℕ) : Prop :=
  let v := padicValNat p ((X-1)-(d-1))
  let z := ((X-1)-(d-1))/p^v
  v ≤ ((Ico 1 (Nat.log p z+2)).filter fun j => p≤2*(z/p^(j-1)%p)).card+
    (if p≤2*(d-1) then 1 else 0)

instance (p X d : ℕ) : Decidable (windowPass p X d) := by unfold windowPass; infer_instance

/-- Each complete higher parameter block has at most this many actual
failures of the cofactor test on a fixed, nonzero root class for X-d. -/
theorem polynomial_failure_bound {A R p c d h m : ℕ} (prime : p.Prime) (odd : Odd p)
    (uA : ¬p∣A) (uR : ¬p∣R) (uc : ¬p∣c) (hd : 0<d)
    (root : A*c^R%p=d) (hh : 0<h) :
    ((range (p^(h*m))).filter (fun j => ¬windowPass p (A*(c+p*j)^R) d)).card ≤
      p^(h*m)-(p^h-((p+1)/2)^h)^m + p^(h*m-m) := by
  let M := p^(h*m)
  let b := (p+1)/2
  let X := fun j => A*(c+p*j)^R
  let W := fun j => X j/p%M
  let G := (range M).filter (fun j => W j∈goodWords p b h m)
  let D := (range M).filter (fun j => p^m∣W j)
  have size : m≤h*m := Nat.le_mul_of_pos_left m hh
  have part : p^m∣M := pow_dvd_pow p size
  have hb : b≤p := by dsimp [b]; have := prime.pos; omega
  have gc : G.card=(p^h-b^h)^m := good_count_parameters prime odd uA uR uc b h m hb
  have dc : D.card=p^(h*m-m) := by
    let S := (range M).filter (fun w => p^m∣w)
    have cnt := count_nat_words prime odd uA uR uc (h*m) S (filter_subset _ _)
    have eq : D=(range M).filter (fun j => W j∈S) := by
      ext j
      have lt : W j<M := Nat.mod_lt _ (pow_pos prime.pos _)
      simp only [D,S,mem_filter,mem_range,lt,true_and]
    rw [eq,cnt]
    exact multiples_in_word prime.pos size
  have dlt : d<p := root ▸ Nat.mod_lt _ prime.pos
  have incl : (range M).filter (fun j => ¬windowPass p (X j) d) ⊆ ((range M)\G) ∪ D := by
    intro j hj
    obtain ⟨lim,bad⟩ := mem_filter.mp hj
    by_cases hg : j∈G
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨lim,?_⟩
      by_contra no
      have ndiv : ¬p^m∣X j/p := fun dv => no ((Nat.dvd_mod_iff part).mpr dv)
      have same : c+p*j ≡ c [MOD p] := by
        change (c+p*j)%p=c%p
        simp
      have liftEq : X j%p=A*c^R%p := (same.pow R).mul_left A
      have hit : X j%p=d := liftEq.trans root
      exact bad (window_from_word prime hd dlt hit (mem_filter.mp hg).2 ndiv)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨lim,hg⟩)
  have ub := (card_le_card incl).trans (card_union_le _ _)
  rwa [card_sdiff_of_subset (filter_subset _ _),card_range,gc,dc] at ub

def lossCount (p h m : ℕ) : ℕ :=
  p^(h*m)-(p^h-((p+1)/2)^h)^m+p^(h*m-m)

def badPrime (p L X : ℕ) : Prop :=
  0<X%p ∧ X%p≤L ∧ ¬windowPass p X (X%p)

instance (p L X : ℕ) : Decidable (badPrime p L X) := by unfold badPrime; infer_instance

theorem class_loss {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (c L h m : ℕ) (hh : 0<h) :
    ((range (p^(h*m))).filter (fun j => badPrime p L (A*(c+p*j)^R))).card ≤ lossCount p h m := by
  let d := A*c^R%p
  have residue (j : ℕ) : A*(c+p*j)^R%p=d := by
    have eq : c+p*j ≡ c [MOD p] := by change (c+p*j)%p=c%p; simp
    exact (eq.pow R).mul_left A
  by_cases pos : 0<d
  · have unit : ¬p∣A*c^R := fun dv => pos.ne' (Nat.mod_eq_zero_of_dvd dv)
    have uA : ¬p∣A := fun dv => unit (dvd_mul_of_dvd_left dv _)
    have uR : ¬p∣R := fun dv => uA (dv.trans align)
    have uc : ¬p∣c := fun dv => unit (dvd_mul_of_dvd_right (dv.trans (dvd_pow_self _ hr.ne')) _)
    apply (card_le_card _).trans (polynomial_failure_bound prime odd uA uR uc pos rfl hh)
    intro j hj
    obtain ⟨lim,obstruction⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨lim,residue j ▸ obstruction.2.2⟩
  · have empty : ((range (p^(h*m))).filter (fun j => badPrime p L (A*(c+p*j)^R)))=∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro j _ bad
      exact pos (residue j ▸ bad.1)
    simp [empty]

theorem group_range (f : ℕ → ℕ) (M p : ℕ) :
    ∑t∈range (M*p),f t = ∑j∈range M, ∑c∈range p,f (j*p+c) := by
  induction M with
  | zero => simp
  | succ M ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem count_indicator (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (∑j∈range N, if P j then 1 else 0) = ((range N).filter P).card := by
  simpa only [Nat.cast_id] using Finset.sum_boole (R := ℕ) P (range N)

theorem block_loss {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (S L h m : ℕ) (hh : 0<h) :
    ((range (p^(h*m)*p)).filter (fun j => badPrime p L (A*(S+j)^R))).card ≤ p*lossCount p h m := by
  let f := fun t => if badPrime p L (A*(S+t)^R) then 1 else 0
  have eq := count_indicator (fun t => badPrime p L (A*(S+t)^R)) (p^(h*m)*p)
  change (∑t∈range (p^(h*m)*p),f t)=_ at eq
  rw [←eq,group_range,sum_comm]
  calc
    _ ≤ ∑c∈range p,lossCount p h m := by
      apply sum_le_sum
      intro c _
      have row := class_loss prime odd hr align (S+c) L h m hh
      rw [←count_indicator] at row
      simpa only [f,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,Nat.mul_comm] using row
    _ = _ := by simp

/-- Uniform local bound in any interval, including its two endpoints. -/
theorem interval_loss {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (S N L h m : ℕ) (hh : 0<h) :
    let B := p^(h*m)*p
    ((range N).filter (fun j => badPrime p L (A*(S+j)^R))).card ≤ (N/B+1)*(p*lossCount p h m) := by
  let B := p^(h*m)*p
  have bp : 0<B := Nat.mul_pos (pow_pos prime.pos _) prime.pos
  let blocks := N/B+1
  have bound : N≤blocks*B := by
    have rem := Nat.mod_lt N bp
    have dec := Nat.mod_add_div N B
    dsimp [blocks]
    rw [Nat.succ_mul,Nat.mul_comm (N/B)]
    omega
  have sub := Finset.filter_subset_filter (p := fun j => badPrime p L (A*(S+j)^R)) (range_mono bound)
  apply (card_le_card sub).trans
  rw [←count_indicator,group_range]
  calc
    _ ≤ ∑k∈range blocks,p*lossCount p h m := by
      apply sum_le_sum
      intro k _
      have row := block_loss prime odd hr align (S+k*B) L h m hh
      rw [←count_indicator] at row
      simpa only [Nat.add_assoc] using row
    _ = _ := by simp [blocks,B]

theorem power_deficit (a d q : ℕ) (hd : d≤a) :
    a^q-(a-d)^q ≤ d*q*a^(q-1) := by
  have b : ((a-d:ℕ):ℤ)≤a := by exact_mod_cast Nat.sub_le a d
  have left : (0:ℤ)≤(a:ℤ)^q-((a-d:ℕ):ℤ)^q := sub_nonneg.mpr (by gcongr)
  have diff : (a:ℤ)-((a-d:ℕ):ℤ)=d := by rw [Nat.cast_sub hd]; ring
  have estimate := abs_pow_sub_pow_le (a:ℤ) ((a-d:ℕ):ℤ) q
  rw [abs_of_nonneg left,diff,abs_of_nonneg (by positivity : 0≤(d:ℤ)),
    abs_of_nonneg (by positivity : 0≤(a:ℤ)),abs_of_nonneg (by positivity : 0≤((a-d:ℕ):ℤ)),max_eq_left b] at estimate
  have mono : (a-d)^q≤a^q := by gcongr; exact Nat.sub_le _ _
  exact_mod_cast (by
    rw [Nat.cast_sub mono]
    push_cast
    exact estimate : ((a^q-(a-d)^q:ℕ):ℤ) ≤ ((d*q*a^(q-1):ℕ):ℤ))

theorem normalized_loss {p q : ℕ} (hp : 3≤p) (hq : 0<q) :
    3^q * lossCount p q q ≤ (q*2^q+1)*p^(q*q) := by
  let b := (p+1)/2
  have bp : b≤p := by dsimp [b]; omega
  have th : 3*b≤2*p := by dsimp [b]; omega
  have small : b^q≤p^q := by gcongr
  have exp : p^q*(p^q)^(q-1)=p^(q*q) := by
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤q),pow_mul]
  have first : 3^q*(p^(q*q)-(p^q-b^q)^q) ≤ q*2^q*p^(q*q) := by
    have approx := power_deficit (p^q) (b^q) q small
    rw [←pow_mul] at approx
    calc
      _ ≤ 3^q*(b^q*q*(p^q)^(q-1)) := Nat.mul_le_mul_left _ approx
      _ = q*(3*b)^q*(p^q)^(q-1) := by rw [mul_pow]; ring
      _ ≤ q*(2*p)^q*(p^q)^(q-1) := by gcongr
      _ = q*2^q*p^(q*q) := by rw [mul_pow,←exp]; ring
  have sz : q≤q*q := Nat.le_mul_of_pos_left q hq
  have second : 3^q*p^(q*q-q)≤p^(q*q) := calc
    _ ≤ p^q*p^(q*q-q) := by gcongr
    _ = _ := by rw [←pow_add]; congr 1; omega
  change 3^q*((p^(q*q)-(p^q-b^q)^q)+_)≤_
  rw [Nat.mul_add,Nat.add_mul,one_mul]
  exact Nat.add_le_add first second

theorem normalized_interval {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (S N L q : ℕ) (hq : 0<q) (large : p^(q*q)*p≤N) :
    3^q*((range N).filter (fun j => badPrime p L (A*(S+j)^R))).card ≤
      2*N*(q*2^q+1) := by
  let B := p^(q*q)*p
  have hp : 3≤p := by have le := prime.two_le; obtain ⟨k,hk⟩ := odd; omega
  have localBound := interval_loss prime odd hr align S N L q q hq
  have times := Nat.mul_le_mul_left (3^q) localBound
  have blocks : (N/B+1)*B≤2*N := by
    have one := Nat.div_mul_le_self N B
    rw [Nat.succ_mul]
    omega
  calc
    _ ≤ 3^q*((N/B+1)*(p*lossCount p q q)) := times
    _ = (N/B+1)*p*(3^q*lossCount p q q) := by ring
    _ ≤ (N/B+1)*p*((q*2^q+1)*p^(q*q)) :=
      Nat.mul_le_mul_left _ (normalized_loss hp hq)
    _ = ((N/B+1)*B)*(q*2^q+1) := by dsimp only [B]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ blocks

def primeBand (P : ℕ) : Finset ℕ := (Ioc 0 P).filter (fun p => p.Prime ∧ 3≤p)

def bandFailures (A R S N L P : ℕ) : Finset ℕ :=
  (primeBand P).biUnion (fun p => (range N).filter (fun t => badPrime p L (A*(S+t)^R)))

theorem band_bound {A R : ℕ} (hr : 0<R) (align : R∣A) (S N L P q : ℕ)
    (hq : 0<q) (large : P^(q*q)*P≤N) :
    3^q*(bandFailures A R S N L P).card ≤ P*(2*N*(q*2^q+1)) := by
  let F := fun p => (range N).filter (fun t => badPrime p L (A*(S+t)^R))
  have cardP : (primeBand P).card≤P := by
    calc
      _ ≤ (Ioc 0 P).card := card_le_card (filter_subset _ _)
      _ = P := by simp
  calc
    _ ≤ 3^q*∑p∈primeBand P,(F p).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑p∈primeBand P,3^q*(F p).card := mul_sum ..
    _ ≤ ∑p∈primeBand P,2*N*(q*2^q+1) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨bounds,prime,gt⟩ := mem_filter.mp hp
      have up := (mem_Ioc.mp bounds).2
      have lim : p^(q*q)*p≤P^(q*q)*P := by gcongr
      exact normalized_interval prime (prime.odd_of_ne_two (by omega)) hr align S N L q hq (lim.trans large)
    _ = (primeBand P).card*(2*N*(q*2^q+1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cardP

def blockWidth (s : ℕ) : ℕ := 8*(s+1)

theorem scale_budget (s : ℕ) :
    2*(2^s)^2*(blockWidth s*2^(blockWidth s)+1) ≤ 3^(blockWidth s) := by
  induction s with
  | zero => decide
  | succ s ih =>
    let q := blockWidth s
    have ge : 8≤q := by dsimp [q,blockWidth]; omega
    have step : blockWidth (s+1)=q+8 := by dsimp [q,blockWidth]; omega
    have grow : (q+8)*2^(q+8)+1≤512*(q*2^q+1) := calc
      _ = (q+8)*(2^q*256)+1 := by rw [pow_add]; norm_num
      _ ≤ (2*q)*(2^q*256)+1 := by gcongr; omega
      _ ≤ _ := by ring_nf; omega
    rw [step]
    calc
      _ ≤ 2*(2^(s+1))^2*(512*(q*2^q+1)) := Nat.mul_le_mul_left _ grow
      _ = 2048*(2*(2^s)^2*(q*2^q+1)) := by rw [pow_succ]; ring
      _ ≤ 2048*3^q := Nat.mul_le_mul_left _ ih
      _ ≤ 3^(q+8) := by rw [pow_add]; norm_num; omega

/-- In every sufficiently long interval, at most one parameter in 2^s
can fail any of the local tests at odd primes at most 2^s. The cutoff
grows with the interval length and the polynomial family stays fixed. -/
theorem growing_band {A R : ℕ} (hr : 0<R) (align : R∣A) (S N L s : ℕ)
    (large : (2^s)^(blockWidth s*blockWidth s)*(2^s)≤N) :
    2^s*(bandFailures A R S N L (2^s)).card ≤ N := by
  let q := blockWidth s
  let P := 2^s
  have hq : 0<q := by dsimp [q,blockWidth]; omega
  have few := band_bound hr align S N L P q hq large
  have result : 3^q*(P*(bandFailures A R S N L P).card)≤3^q*N := calc
    _ = P*(3^q*(bandFailures A R S N L P).card) := by ring
    _ ≤ P*(P*(2*N*(q*2^q+1))) := Nat.mul_le_mul_left _ few
    _ = (2*P^2*(q*2^q+1))*N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (scale_budget s)
  exact Nat.le_of_mul_le_mul_left result (by positivity : 0<3^q)

theorem square_avoid {p X : ℕ} (hp : p.Prime) (le : p≤X) (square : p^2∣X) :
    ¬p^2∣X-p := by
  intro bad
  have dv := Nat.dvd_sub square bad
  have eq : X-(X-p)=p := by omega
  rw [eq] at dv
  have small := Nat.le_of_dvd hp.pos dv
  nlinarith [hp.two_le]

theorem aligned_square {p L X : ℕ} (prime : p.Prime) (le : p≤L) (align : L.factorial^2∣X) :
    p^2∣X := (pow_dvd_pow_of_dvd (Nat.dvd_factorial prime.pos le) 2).trans align

/-- For all primes within the band, an aligned parameter outside the
exceptional set satisfies the exact window inequality in the registered
reduction. The endpoint p=k+1 is covered even though its residue is zero. -/
theorem medium_window {A R S N k P t : ℕ} (hk : 17≤k) (inRange : t∈range N)
    (clear : t∉bandFailures A R S N (k+1) P)
    (large : k+2≤A*(S+t)^R) (align : (k+1).factorial^2∣A*(S+t)^R) :
    ∀ i≤k, ∀ p : ℕ, p.Prime → k<p → p≤P → p∣(A*(S+t)^R-1)-i →
      windowPass p (A*(S+t)^R) (i+1) := by
  let X := A*(S+t)^R
  change k+2≤X at large
  change (k+1).factorial^2∣X at align
  intro i hi p hp gkp top dv
  change p∣(X-1)-i at dv
  change windowPass p X (i+1)
  by_cases low : i+1<p
  · have root : X%p=i+1 := by
      obtain ⟨z,hz⟩ := dv
      have recX : X=(i+1)+p*z := by omega
      rw [recX,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
    by_contra bad
    apply clear
    apply mem_biUnion.mpr
    have member : p∈primeBand P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,top⟩,hp,by omega⟩
    refine ⟨p,member,mem_filter.mpr ⟨inRange,?_⟩⟩
    change 0<X%p ∧ X%p≤k+1 ∧ ¬windowPass p X (X%p)
    rw [root]
    exact ⟨by omega,by omega,bad⟩
  · have eq : i+1=p := by omega
    have pk : p=k+1 := by omega
    have squared := aligned_square hp pk.le align
    have avoid := square_avoid hp (by omega : p≤X) squared
    have val : padicValNat p (X-p)≤1 := by
      by_contra! tooLarge
      exact avoid ((pow_dvd_pow p (by omega : 2≤padicValNat p (X-p))).trans pow_padicValNat_dvd)
    have diff : (X-1)-((i+1)-1)=X-p := by omega
    unfold windowPass
    dsimp only
    rw [diff,if_pos (by omega : p≤2*((i+1)-1))]
    omega

theorem outside_of_margin {F : Finset ℕ} {A R S N k s : ℕ} (hr : 0<R) (align : R∣A)
    (large : (2^s)^(blockWidth s*blockWidth s)*(2^s)≤N)
    (many : N<2^s*F.card) : ∃ t∈F, t∉bandFailures A R S N (k+1) (2^s) := by
  by_contra! all
  have small := Nat.mul_le_mul_left (2^s) (card_le_card all)
  exact (not_lt_of_ge (small.trans (growing_band hr align S N (k+1) s large))) many


open Polynomial

/-- Each shifted congruence has at most R starting parameter classes. -/
theorem root_choices {A R p : ℕ} (prime : p.Prime) (unit : ¬p∣A) (hr : 0<R) (S d : ℕ) :
    ((range p).filter (fun c => A*(S+c)^R%p=d)).card ≤ R := by
  letI : Fact p.Prime := ⟨prime⟩
  let f : Polynomial (ZMod p) := C (A:ZMod p)*Polynomial.X^R-C (d:ZMod p)
  have ua : (A:ZMod p)≠0 := fun eq => unit ((ZMod.natCast_eq_zero_iff A p).mp eq)
  have nf : f≠0 := by
    intro eq
    have v := congrArg (fun g : Polynomial (ZMod p) => g.coeff R) eq
    exact ua (by simpa only [f,coeff_sub,coeff_C_mul,coeff_X_pow_self,
      coeff_C_of_ne_zero hr.ne',coeff_zero,mul_one,sub_zero] using v)
  have deg : f.natDegree≤R := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C_mul ua,natDegree_X_pow,natDegree_C]
    simp
  apply (card_le_card_of_injOn (s:=(range p).filter (fun c => A*(S+c)^R%p=d))
      (t:=f.roots.toFinset) (fun c : ℕ => ((S+c:ℕ):ZMod p)) ?_ ?_).trans
      ((Multiset.toFinset_card_le _).trans ((card_roots' f).trans deg))
  · intro c hc
    have x := congrArg (fun n : ℕ => (n:ZMod p)) (mem_filter.mp hc).2
    rw [ZMod.natCast_mod] at x
    apply Multiset.mem_toFinset.mpr
    apply (mem_roots nf).mpr
    change Polynomial.eval _ f=0
    simp only [f,eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero]
    exact_mod_cast x
  · intro a ha b hb eq
    have same := (ZMod.natCast_eq_natCast_iff _ _ p).mp eq
    exact (Nat.ModEq.add_left_cancel' S same).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)

def activeClasses (A R p S L : ℕ) : Finset ℕ :=
  (range p).filter fun c => 0<A*(S+c)^R%p ∧ A*(S+c)^R%p≤L

theorem classes_le {A R p : ℕ} (prime : p.Prime) (hr : 0<R) (S L : ℕ) :
    (activeClasses A R p S L).card≤L*R := by
  by_cases div : p∣A
  · have empty : activeClasses A R p S L=∅ := by
      apply filter_eq_empty_iff.mpr
      intro c _ h
      have z := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left div ((S+c)^R))
      omega
    simp [empty]
  · let F := fun d => (range p).filter (fun c => A*(S+c)^R%p=d)
    have sub : activeClasses A R p S L⊆(Icc 1 L).biUnion F := by
      intro c hc
      obtain ⟨lim,lo,hi⟩ := mem_filter.mp hc
      exact mem_biUnion.mpr ⟨_,mem_Icc.mpr ⟨lo,hi⟩,mem_filter.mpr ⟨lim,rfl⟩⟩
    calc
      _ ≤ _ := (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑d∈Icc 1 L,R := sum_le_sum (fun d _ => root_choices prime div hr S d)
      _ = _ := by simp [Nat.card_Icc]

/-- In a square interval of prime sizes the multiples of distinct primes
are disjoint below the upper endpoint. This bounds the reciprocal sum
uniformly without invoking a prime-number estimate. -/
theorem square_shell (U : ℕ) (hu : 0<U) :
    ∑p∈((Ioc U (U*U)).filter Nat.Prime), (1:ℚ)/p ≤ 2 := by
  let B := U*U
  let primes := (Ioc U B).filter Nat.Prime
  let F := fun p => (range B).filter (fun j => p∣j+1)
  have pairwise : (↑primes : Set ℕ).PairwiseDisjoint F := by
    intro p hp q hq ne
    obtain ⟨pi,pp⟩ := mem_filter.mp hp
    obtain ⟨qi,qp⟩ := mem_filter.mp hq
    have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr
      (fun div => ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp div))
    apply disjoint_left.mpr
    intro j jP jQ
    obtain ⟨bound,pj⟩ := mem_filter.mp jP
    have dvd := cop.mul_dvd_of_dvd_of_dvd pj (mem_filter.mp jQ).2
    have lim := Nat.le_of_dvd (Nat.succ_pos j) dvd
    have up : p*q≤B := lim.trans (mem_range.mp bound)
    exact (not_lt_of_ge up) (Nat.mul_lt_mul_of_lt_of_le (mem_Ioc.mp pi).1
      (mem_Ioc.mp qi).1.le qp.pos)
  have count : ∑p∈primes,B/p ≤ B := calc
    _ = ∑p∈primes,(F p).card := sum_congr rfl (fun p _ => (Nat.card_multiples B p).symm)
    _ = (primes.biUnion F).card := (card_biUnion pairwise).symm
    _ ≤ (range B).card := by
        apply card_le_card
        intro j hj
        obtain ⟨p,_,hm⟩ := mem_biUnion.mp hj
        exact (mem_filter.mp hm).1
    _ = _ := card_range _
  have bp : 0<(B:ℚ) := by exact_mod_cast Nat.mul_pos hu hu
  calc
    _ ≤ ∑p∈primes, 2*((B/p:ℕ):ℚ)/B := by
        apply sum_le_sum
        intro p hp
        obtain ⟨bounds,pr⟩ := mem_filter.mp hp
        have pp := pr.pos
        have atLeast := Nat.div_pos (mem_Ioc.mp bounds).2 pp
        have rem := Nat.mod_lt B pp
        have dec := Nat.mod_add_div B p
        have two : B≤2*(B/p)*p := by
          have one : p≤(B/p)*p := Nat.le_mul_of_pos_left p atLeast
          rw [Nat.mul_comm p] at dec
          nlinarith only [rem,dec,one]
        apply (div_le_div_iff₀ (by exact_mod_cast pp) bp).mpr
        simpa only [one_mul] using (show (B:ℚ)≤2*((B/p:ℕ):ℚ)*p by exact_mod_cast two)
    _ = 2*(∑p∈primes,((B/p:ℕ):ℚ))/B := by rw [←sum_div,←mul_sum]
    _ ≤ 2 := by
        apply (div_le_iff₀ bp).mpr
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast count) (by norm_num)

theorem sparse_block {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (S L h m : ℕ) (hh : 0<h) :
    ((range (p^(h*m)*p)).filter (fun j => badPrime p L (A*(S+j)^R))).card ≤
      L*R*lossCount p h m := by
  let active := fun c : ℕ => 0<A*(S+c)^R%p ∧ A*(S+c)^R%p≤L
  rw [←count_indicator,group_range,sum_comm]
  calc
    _ ≤ ∑c∈range p, if active c then lossCount p h m else 0 := by
      apply sum_le_sum
      intro c _
      by_cases avail : active c
      · rw [if_pos avail]
        have row := class_loss prime odd hr align (S+c) L h m hh
        rw [←count_indicator] at row
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm] using row
      · rw [if_neg avail]
        apply Nat.le_of_eq
        apply sum_eq_zero
        intro j _
        apply if_neg
        intro bad
        have same : S+(j*p+c) ≡ S+c [MOD p] := by
          rw [show S+(j*p+c)=(S+c)+p*j by ring]
          change ((S+c)+p*j)%p=(S+c)%p
          simp
        have hit : A*(S+(j*p+c))^R%p=A*(S+c)^R%p := (same.pow R).mul_left A
        exact avail ⟨hit ▸ bad.1,hit ▸ bad.2.1⟩
    _ = (activeClasses A R p S L).card*lossCount p h m := by
      rw [←Finset.sum_filter]
      simp [active,activeClasses]
    _ ≤ _ := Nat.mul_le_mul_right _ (classes_le prime hr S L)

theorem sparse_count {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (S N L h : ℕ) (hh : 0<h) :
    let B := p^h*p
    ((range N).filter (fun j => badPrime p L (A*(S+j)^R))).card ≤
      (N/B+1)*(L*R*(((p+1)/2)^h+p^(h-1))) := by
  let B := p^h*p
  have bp : 0<B := Nat.mul_pos (pow_pos prime.pos _) prime.pos
  let blocks := N/B+1
  have bound : N≤blocks*B := by
    have rem := Nat.mod_lt N bp
    have dec := Nat.mod_add_div N B
    dsimp [blocks]
    rw [Nat.succ_mul,Nat.mul_comm (N/B)]
    omega
  have sub := Finset.filter_subset_filter (p := fun j => badPrime p L (A*(S+j)^R)) (range_mono bound)
  apply (card_le_card sub).trans
  rw [←count_indicator,group_range]
  have bp2 : (p+1)/2≤p := by have := prime.pos; omega
  have small : ((p+1)/2)^h ≤ p^h := by gcongr
  have loss : lossCount p h 1=((p+1)/2)^h+p^(h-1) := by
    simp only [lossCount,Nat.mul_one,pow_one,Nat.sub_sub_self small]
  calc
    _ ≤ ∑k∈range blocks,L*R*(((p+1)/2)^h+p^(h-1)) := by
      apply sum_le_sum
      intro k _
      have row := sparse_block prime odd hr align (S+k*B) L h 1 hh
      rw [loss,←count_indicator] at row
      simpa only [Nat.mul_one,Nat.add_assoc] using row
    _ = _ := by simp [blocks,B]

/-- The reciprocal factor records how few parameter classes can be roots.
With one digit block, repeated divisors contribute the final extra 1/p. -/
theorem sparse_interval {A R p : ℕ} (prime : p.Prime) (odd : Odd p) (hr : 0<R)
    (align : R∣A) (S N L h : ℕ) (hh : 0<h) (large : p^h*p≤N) :
    (((range N).filter (fun j => badPrime p L (A*(S+j)^R))).card:ℚ)/N ≤
      (2*(L:ℚ)*R/p)*((2/3:ℚ)^h+1/p) := by
  let B := p^h*p
  let b := (p+1)/2
  let E := ((range N).filter (fun j => badPrime p L (A*(S+j)^R))).card
  let loss := b^h+p^(h-1)
  have bp : 0<B := Nat.mul_pos (pow_pos prime.pos _) prime.pos
  have cover : (N/B+1)*B≤2*N := by
    have one := Nat.div_mul_le_self N B
    rw [Nat.succ_mul]
    omega
  have bound := sparse_count prime odd hr align S N L h hh
  have product : E*B ≤ 2*(L*R*loss)*N := calc
    _ ≤ ((N/B+1)*(L*R*loss))*B := Nat.mul_le_mul_right _ bound
    _ = ((N/B+1)*B)*(L*R*loss) := by ring
    _ ≤ (2*N)*(L*R*loss) := Nat.mul_le_mul_right _ cover
    _ = _ := by ring
  have pp : (0:ℚ)<p := by exact_mod_cast prime.pos
  have pb : (0:ℚ)<B := by exact_mod_cast bp
  have pn : (0:ℚ)<N := by exact_mod_cast bp.trans_le large
  have three : 3≤p := by have le := prime.two_le; obtain ⟨k,hk⟩ := odd; omega
  have bsmall : (b:ℚ)/p≤2/3 := by
    apply (div_le_div_iff₀ pp (by norm_num)).mpr
    exact_mod_cast (by dsimp [b]; omega : b*3≤2*p)
  have ratio : (loss:ℚ)/(p:ℚ)^h=((b:ℚ)/p)^h+1/p := by
    obtain ⟨v,eq⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    dsimp only [loss]
    rw [eq,Nat.succ_sub_one]
    push_cast
    rw [div_pow]
    simp only [pow_succ]
    field_simp [ne_of_gt pp]
  calc
    (E:ℚ)/N ≤ 2*((L:ℚ)*R*(loss:ℚ))/B := (div_le_div_iff₀ pn pb).mpr (by exact_mod_cast product)
    _ = (2*(L:ℚ)*R/p)*((loss:ℚ)/(p:ℚ)^h) := by
      dsimp only [B]
      push_cast
      ring
    _ ≤ _ := by
      rw [ratio]
      gcongr

/-- Extending the prime cutoff from U to U² costs a bounded amount, uniformly in U.
The factor coming from the polynomial roots is retained in the sum over primes. -/
theorem square_step {A R : ℕ} (hr : 0<R) (align : R∣A) (S N L U h : ℕ)
    (hu : 2≤U) (hh : 0<h) (large : (U*U)^(h+1)≤N) :
    ((bandFailures A R S N L (U*U)).card:ℚ)/N ≤
      ((bandFailures A R S N L U).card:ℚ)/N +
      4*(L:ℚ)*R*((2/3:ℚ)^h+1/U) := by
  let F := fun p => (range N).filter (fun t => badPrime p L (A*(S+t)^R))
  let shell := (Ioc U (U*U)).filter Nat.Prime
  have split : bandFailures A R S N L (U*U) ⊆ bandFailures A R S N L U ∪ shell.biUnion F := by
    intro t ht
    obtain ⟨p,hp,hit⟩ := mem_biUnion.mp ht
    obtain ⟨lim,pr,odd⟩ := mem_filter.mp hp
    by_cases small : p≤U
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,small⟩,pr,odd⟩,hit⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨Nat.lt_of_not_ge small,(mem_Ioc.mp lim).2⟩,pr⟩,hit⟩)
  have count := (card_le_card split).trans (card_union_le ..)
  have bound := count.trans (Nat.add_le_add_left (card_biUnion_le (s:=shell) (t:=F)) _)
  have up : (0:ℚ)<U := by exact_mod_cast (by omega : 0<U)
  let c : ℚ := 2*L*R*((2/3:ℚ)^h+1/U)
  let E : ℚ := (bandFailures A R S N L U).card
  calc
    _ ≤ (((bandFailures A R S N L U).card:ℚ) + ∑p∈shell,((F p).card:ℚ))/N := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast bound
    _ = E/N + ∑p∈shell,((F p).card:ℚ)/N := by rw [add_div,sum_div]
    _ ≤ E/N + ∑p∈shell,c*(1/p) := by
      apply add_le_add_right
      apply sum_le_sum
      intro p hp
      obtain ⟨idx,pr⟩ := mem_filter.mp hp
      obtain ⟨lo,hi⟩ := mem_Ioc.mp idx
      have plen : p^h*p≤N := by rw [←pow_succ]; exact (Nat.pow_le_pow_left hi _).trans large
      have inv : (1:ℚ)/p≤1/U := by
        apply div_le_div_of_nonneg_left (by norm_num) up
        exact_mod_cast lo.le
      apply (sparse_interval pr (pr.odd_of_ne_two (by omega)) hr align S N L h hh plen).trans
      calc
        _ ≤ (2*(L:ℚ)*R/p)*((2/3:ℚ)^h+1/U) := by gcongr
        _ = c*(1/p) := by dsimp only [c]; ring
    _ ≤ E/N + c*2 := by
      rw [←mul_sum]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (square_shell U (by omega)) (show 0≤c by dsimp [c]; positivity)) _
    _ = _ := by dsimp only [c,E]; ring

def squareScale (B : ℕ) : ℕ → ℕ
  | 0 => B
  | n+1 => squareScale B n * squareScale B n

theorem squareScale_ge {B : ℕ} (hb : 2≤B) (j : ℕ) : 2 ≤ squareScale B j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- Sum the squared ranges with twice as many digits in each preceding range.
The reciprocal error telescopes, so the number of ranges does not enter the bound. -/
theorem square_scales {A R : ℕ} (hr : 0<R) (align : R∣A) (S N L B j v : ℕ)
    (hb : 2≤B) (hv : 2≤v) (large : (squareScale B j)^(v+1)≤N) :
    ((bandFailures A R S N L (squareScale B j)).card:ℚ)/N ≤
      ((bandFailures A R S N L B).card:ℚ)/N +
      4*(L:ℚ)*R*(2*(2/3:ℚ)^v+2/B-2/(squareScale B j)) := by
  induction j generalizing v with
  | zero =>
    simp only [squareScale]
    have h : 0≤4*(L:ℚ)*R*(2*(2/3:ℚ)^v+2/B-2/B) := by rw [add_sub_cancel_right]; positivity
    linarith
  | succ j ih =>
    let U := squareScale B j
    have hu : 2≤U := squareScale_ge hb j
    change (U*U)^(v+1)≤N at large
    have earlier : U^(2*v+1)≤N := by
      apply le_trans _ large
      rw [←pow_two,←pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have prev := ih (2*v) (by omega) earlier
    have next := square_step hr align S N L U v hu (by omega) large
    let a : ℚ := (2/3:ℚ)^v
    have non : 0≤a := by dsimp [a]; positivity
    have half : a≤1/2 := by
      have h := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤2/3) (by norm_num : (2/3:ℚ)≤1) hv
      dsimp only [a]
      exact h.trans (by norm_num)
    have dec : 2*a^2+a≤2*a := by nlinarith [mul_nonneg non (sub_nonneg.mpr half)]
    have up : (0:ℚ)<U := by exact_mod_cast (by omega : 0<U)
    have tel : 2/((U:ℚ)*U)≤1/U := by
      apply (div_le_div_iff₀ (mul_pos up up) up).mpr
      have two : (2:ℚ)≤U := by exact_mod_cast hu
      nlinarith [mul_nonneg up.le (sub_nonneg.mpr two)]
    let K := 4*(L:ℚ)*R
    have kn : 0≤K := by dsimp [K]; positivity
    change ((bandFailures A R S N L U).card:ℚ)/N ≤ _+K*(2*(2/3:ℚ)^(2*v)+2/B-2/U) at prev
    rw [mul_comm 2 v,pow_mul] at prev
    change ((bandFailures A R S N L U).card:ℚ)/N ≤ _+K*(2*a^2+2/B-2/U) at prev
    change ((bandFailures A R S N L (U*U)).card:ℚ)/N ≤ _+K*(a+1/U) at next
    change ((bandFailures A R S N L (U*U)).card:ℚ)/N ≤ _+K*(2*a+2/B-2/((U*U:ℕ):ℚ))
    push_cast
    have localSum : (2*a^2+2/B-2/U)+(a+1/U)≤2*a+2/B-2/((U:ℚ)*U) := by
      simp only [div_eq_mul_inv] at tel ⊢
      linarith only [dec,tel]
    have weighted := mul_le_mul_of_nonneg_left localSum kn
    rw [mul_add K] at weighted
    linarith only [prev,next,weighted]

/-- A positive power range of prime sizes has uniformly small exceptional density.
This estimate holds for every starting point S and any number of squared ranges. -/
theorem power_cutoff {A R : ℕ} (hr : 0<R) (align : R∣A) (S N L s j v : ℕ)
    (hs : 0<s) (hv : 2≤v)
    (baseLarge : (2^s)^(blockWidth s*blockWidth s)*(2^s)≤N)
    (large : (squareScale (2^s) j)^(v+1)≤N) :
    ((bandFailures A R S N L (squareScale (2^s) j)).card:ℚ)/N ≤
      1/(2^s:ℕ)+8*(L:ℚ)*R*((2/3:ℚ)^v+1/(2^s:ℕ)) := by
  let B : ℕ := 2^s
  have hb : 2≤B := by exact (Nat.le_pow (by omega : 0<s) (a:=2))
  have bp : (0:ℚ)<B := by exact_mod_cast (by omega : 0<B)
  have np : (0:ℚ)<N := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (2^s)^(blockWidth s*blockWidth s)*(2^s)) baseLarge)
  have first : ((bandFailures A R S N L B).card:ℚ)/N ≤ 1/B := by
    apply (div_le_div_iff₀ np bp).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast growing_band hr align S N L s baseLarge
  have rest := square_scales hr align S N L B j v hb hv large
  have adjust : (0:ℚ) ≤ 4*L*R*(2/(squareScale B j)) := by positivity
  change ((bandFailures A R S N L (squareScale B j)).card:ℚ)/N ≤
    1/B+8*(L:ℚ)*R*((2/3:ℚ)^v+1/B)
  simp only [div_eq_mul_inv] at rest first adjust ⊢
  ring_nf at rest first adjust ⊢
  linarith only [rest,first,adjust]

theorem failure_mono (A R S N L : ℕ) {T P : ℕ} (le : T≤P) :
    bandFailures A R S N L T ⊆ bandFailures A R S N L P := by
  intro j hj
  obtain ⟨p,hp,hj⟩ := mem_biUnion.mp hj
  obtain ⟨bounds,pr,odd⟩ := mem_filter.mp hp
  obtain ⟨lo,hi⟩ := mem_Ioc.mp bounds
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,hi.trans le⟩,pr,odd⟩,hj⟩

theorem squareScale_grows {B : ℕ} (hb : 2≤B) (j : ℕ) : j+2 ≤ squareScale B j := by
  induction j with
  | zero => exact hb
  | succ j ih =>
    rw [squareScale]
    nlinarith only [ih,Nat.zero_le j,sq_nonneg ((squareScale B j:ℤ)-2)]

theorem integer_power_cutoff {A R : ℕ} (hr : 0<R) (align : R∣A) (S N L s T v : ℕ)
    (hs : 0<s) (hv : 2≤v) (baseLarge : (2^s)^(blockWidth s*blockWidth s)*(2^s)≤N)
    (large : T^(2*(v+1))≤N) :
    ((bandFailures A R S N L T).card:ℚ)/N ≤
      1/(2^s:ℕ)+8*(L:ℚ)*R*((2/3:ℚ)^v+1/(2^s:ℕ)) := by
  let B : ℕ := 2^s
  have hb : 2≤B := Nat.le_pow hs
  by_cases small : T≤B
  · have lim : B*(bandFailures A R S N L T).card ≤ N :=
      (Nat.mul_le_mul_left B (card_le_card (failure_mono A R S N L small))).trans
        (growing_band hr align S N L s baseLarge)
    have bp : (0:ℚ)<B := by exact_mod_cast (by omega : 0<B)
    have np : (0:ℚ)<N := by
      exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < (2^s)^(blockWidth s*blockWidth s)*(2^s)) baseLarge)
    have first : ((bandFailures A R S N L T).card:ℚ)/N ≤ 1/B := by
      apply (div_le_div_iff₀ np bp).mpr
      rw [one_mul,mul_comm]
      exact_mod_cast lim
    exact first.trans (le_add_of_nonneg_right (by positivity))
  · have ex : ∃ j, T ≤ squareScale B j := ⟨T,(Nat.le_add_right T 2).trans (squareScale_grows hb T)⟩
    have covered := Nat.find_spec ex
    have nz : Nat.find ex≠0 := by intro eq; rw [eq] at covered; exact small covered
    obtain ⟨j,eq⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have prev : squareScale B j<T := Nat.lt_of_not_ge (Nat.find_min ex (by omega : j<Nat.find ex))
    rw [eq,squareScale] at covered
    have reach : (squareScale B (j+1))^(v+1)≤N := by
      rw [squareScale]
      apply le_trans _ large
      rw [pow_mul,pow_two]
      gcongr <;> exact prev.le
    have bound := power_cutoff hr align S N L s (j+1) v hs hv baseLarge reach
    apply le_trans _ bound
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast card_le_card (failure_mono A R S N L covered)

/-- For any desired exceptional fraction, one fixed positive power of the interval
length is a valid prime cutoff in every sufficiently long interval. -/


def squareClass (A S N p d : ℕ) : Finset ℕ :=
  (range N).filter fun j => A*(S+j) ≡ d [MOD p^2]

theorem square_class_count {A p : ℕ} (pr : p.Prime) (unit : ¬p∣A) (S N d : ℕ) :
    (squareClass A S N p d).card ≤ N/p^2+1 := by
  have hc := (pr.coprime_iff_not_dvd.mpr unit).pow_left 2
  calc
    _ ≤ (range (N/p^2+1)).card := by
      apply card_le_card_of_injOn (fun j : ℕ => j/p^2)
      · intro j hj
        apply mem_range.mpr
        apply Nat.lt_succ_of_le
        exact Nat.div_le_div_right (mem_range.mp (mem_filter.mp hj).1).le
      · intro i hi j hj eq
        obtain ⟨_,h1⟩ := mem_filter.mp hi
        obtain ⟨_,h2⟩ := mem_filter.mp hj
        have residues : i ≡ j [MOD p^2] := Nat.ModEq.add_left_cancel' S
          (Nat.ModEq.cancel_left_of_coprime hc (h1.trans h2.symm))
        change i%(p^2)=j%(p^2) at residues
        change i/(p^2)=j/(p^2) at eq
        have x := Nat.mod_add_div i (p^2)
        rw [residues,eq] at x
        exact x.symm.trans (Nat.mod_add_div j (p^2))
    _ = _ := card_range _

def squareRow (A S N p d : ℕ) : Finset ℕ :=
  if p.Prime ∧ ¬p∣A then squareClass A S N p d else ∅

theorem square_row_count (A S N p d : ℕ) :
    (squareRow A S N p d).card ≤ N/p^2+1 := by
  unfold squareRow
  split
  next h => exact square_class_count h.1 h.2 S N d
  next => simp

def highSquares (A S N L T B : ℕ) : Finset ℕ :=
  (Icc 1 L).biUnion fun d => (range B).biUnion fun r => squareRow A S N (T+r+1) d

theorem inverse_square_tail (T B : ℕ) (ht : 0<T) :
    ∑r∈range B,(1:ℚ)/((T:ℚ)+r+1)^2 ≤ 1/T-1/((T:ℚ)+B) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ,Nat.cast_succ]
    let u : ℚ := (T:ℚ)+B
    have up : 0<u := by dsimp [u]; positivity
    have step : (1:ℚ)/(u+1)^2 ≤ 1/u-1/(u+1) := by
      field_simp [up.ne',(show 0<u+1 by linarith).ne']
      nlinarith
    have eq : (T:ℚ)+(B+1)=u+1 := by dsimp only [u]; ring
    rw [eq]
    change _+1/(u+1)^2 ≤ 1/T-1/(u+1)
    change _ ≤ 1/(T:ℚ)-1/u at ih
    linarith

/-- In a linear family the total cost of square factors above T is bounded
by the tail of the convergent reciprocal-square sum, with one rounding term
for each prime size under consideration. -/
theorem high_square_count (A S N L T B : ℕ) (ht : 0<T) :
    ((highSquares A S N L T B).card:ℚ) ≤ L*((N:ℚ)/T+B) := by
  have bound (d : ℕ) : (((range B).biUnion fun r => squareRow A S N (T+r+1) d).card:ℚ) ≤
      (N:ℚ)/T+B := by
    have cast : (((range B).biUnion fun r => squareRow A S N (T+r+1) d).card:ℚ) ≤
        ∑r∈range B,((squareRow A S N (T+r+1) d).card:ℚ) := by exact_mod_cast card_biUnion_le
    calc
      _ ≤ _ := cast
      _ ≤ ∑r∈range B,((N:ℚ)*(1/((T:ℚ)+r+1)^2)+1) := by
        apply sum_le_sum
        intro r _
        let p := T+r+1
        have pq : (0:ℚ)<p := by dsimp [p]; positivity
        have frac : ((N/p^2:ℕ):ℚ)≤(N:ℚ)/(p:ℚ)^2 := by
          apply (le_div_iff₀ (pow_pos pq _)).mpr
          exact_mod_cast Nat.div_mul_le_self N (p^2)
        have one : ((squareRow A S N p d).card:ℚ)≤((N/p^2:ℕ):ℚ)+1 := by
          exact_mod_cast square_row_count A S N p d
        apply one.trans
        have eq : (p:ℚ)=T+r+1 := by dsimp only [p]; push_cast; ring
        rw [eq] at frac
        simpa only [div_eq_mul_inv,one_mul] using add_le_add_left frac 1
      _ = (N:ℚ)*(∑r∈range B,(1:ℚ)/((T:ℚ)+r+1)^2)+B := by rw [sum_add_distrib,←mul_sum]; simp
      _ ≤ _ := by
        have tail := inverse_square_tail T B ht
        have non : (0:ℚ)≤1/((T:ℚ)+B) := by positivity
        have suffices' : ∑r∈range B,(1:ℚ)/((T:ℚ)+r+1)^2≤(1:ℚ)/T := by linarith
        simpa only [div_eq_mul_inv,one_mul] using add_le_add_left
          (mul_le_mul_of_nonneg_left suffices' (show 0≤(N:ℚ) by positivity)) (B:ℚ)
  have outer : ((highSquares A S N L T B).card:ℚ) ≤
      ∑d∈Icc 1 L,(((range B).biUnion fun r => squareRow A S N (T+r+1) d).card:ℚ) := by
    exact_mod_cast card_biUnion_le
  apply outer.trans
  calc
    _ ≤ ∑d∈Icc 1 L,((N:ℚ)/T+B) := sum_le_sum (fun d _ => bound d)
    _ = _ := by simp [Nat.card_Icc]; ring

theorem high_square_mem {A S N L T B t d p : ℕ} (inside : t∈range N)
    (dl : 0<d) (dh : d≤L) (ltop : L≤T) (prime : p.Prime) (high : T<p)
    (bound : p≤B) (valid : d<A*(S+t)) (dv : p^2∣A*(S+t)-d) :
    t∈highSquares A S N L T B := by
  let X := A*(S+t)
  change d<X at valid
  change p^2∣X-d at dv
  have pd : p∣X-d := (dvd_pow_self p (by decide : (2:ℕ)≠0)).trans dv
  have unit : ¬p∣A := by
    intro div
    have px : p∣X := dvd_mul_of_dvd_left div _
    have small := Nat.dvd_sub px pd
    rw [show X-(X-d)=d by omega] at small
    have := Nat.le_of_dvd dl small
    omega
  have congr : X ≡ d [MOD p^2] := by
    obtain ⟨v,hv⟩ := dv
    have eq : X=d+p^2*v := by omega
    rw [eq]
    change (d+p^2*v)%(p^2)=d%(p^2)
    simp
  refine mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨dl,dh⟩,?_⟩
  refine mem_biUnion.mpr ⟨p-T-1,mem_range.mpr (by omega),?_⟩
  rw [show T+(p-T-1)+1=p by omega,squareRow,if_pos ⟨prime,unit⟩]
  exact mem_filter.mpr ⟨inside,congr⟩

theorem linear_square_top {A N t d p : ℕ} (inside : t∈range N)
    (large : d<A*(N+t)) (dv : p^2∣A*(N+t)-d) :
    p≤Nat.sqrt (2*A*N) := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt large) dv
  apply Nat.le_sqrt.mpr
  rw [←pow_two]
  apply h.trans
  have lim : N+t≤2*N := by have := mem_range.mp inside; omega
  exact (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left A lim).trans_eq (by ring))

theorem top_small (A N h : ℕ) (size : 2*A*h^2≤N) :
    h*Nat.sqrt (2*A*N)≤N := by
  have sq := Nat.sqrt_le (2*A*N)
  have scaled := Nat.mul_le_mul_left (h*h) sq
  have cap := Nat.mul_le_mul_right N size
  nlinarith only [scaled,cap]

/-- On the dyadic interval of linear parameters N through 2N-1, repeated
prime factors above the chosen fixed threshold have arbitrarily small density. -/
theorem large_square_density (A L h : ℕ) (hh : 0<h) (N T : ℕ)
    (ht : 0<T) (margin : 2*h*L≤T) (size : 2*A*(2*h*L)^2≤N) :
    h*(highSquares A N N L T (Nat.sqrt (2*A*N))).card ≤ N := by
  let B := Nat.sqrt (2*A*N)
  have count := high_square_count A N N L T B ht
  have tailN := top_small A N (2*h*L) size
  have tp : (0:ℚ)<T := by exact_mod_cast ht
  have room : 2*(h:ℚ)*L≤T := by exact_mod_cast margin
  have one : 2*(h:ℚ)*L*((N:ℚ)/T)≤N := by
    rw [←mul_div_assoc]
    apply (div_le_iff₀ tp).mpr
    nlinarith only [mul_le_mul_of_nonneg_right room (show 0≤(N:ℚ) by positivity)]
  have two : 2*(h:ℚ)*L*B≤N := by exact_mod_cast tailN
  have weighted := mul_le_mul_of_nonneg_left count (show 0≤(h:ℚ) by positivity)
  exact_mod_cast (by linarith only [one,two,weighted] :
    (h:ℚ)*(highSquares A N N L T B).card ≤ N)

theorem linear_window_pass {k A N P T t : ℕ} (hk : 17≤k) (ltop : k+1≤T)
    (ht : t∈range N) (offE : t∉bandFailures A 1 N N (k+1) (max P T))
    (offF : t∉highSquares A N N (k+1) T (Nat.sqrt (2*A*N)))
    (large : k+2≤A*(N+t)) (align : (k+1).factorial^2∣A*(N+t))
    (i : ℕ) (hi : i≤k) (p : ℕ) (prime : p.Prime) (kp : k<p)
    (possible : p≤P ∨ p^2∣(A*(N+t)-1)-i) (hit : p∣(A*(N+t)-1)-i) :
    windowPass p (A*(N+t)) (i+1) := by
  by_cases low : p ≤ max P T
  · have pass := @medium_window A 1 N N k (max P T) t hk ht offE
    simp only [pow_one] at pass
    exact pass large align i hi p prime kp low hit
  · have gT : T<p := by omega
    have dv : p^2∣A*(N+t)-(i+1) := by
      simpa only [Nat.sub_sub,Nat.add_comm 1 i] using possible.resolve_left (by omega)
    have valid : i+1<A*(N+t) := by omega
    have top := linear_square_top ht valid dv
    exact False.elim (offF (high_square_mem ht (Nat.succ_pos _) (by omega)
      ltop prime gT top valid dv))

/-- For each fixed linear family in a dyadic interval, arbitrarily few
parameters fail a test at a repeated prime factor of any size, or at any
prime below a fixed positive power of N. Only simple larger primes remain. -/

def linearDigits (L s : ℕ) : ℕ := 2*(s+L+6)

theorem two_growth (n : ℕ) : n+1 ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem linear_budget (L s : ℕ) :
    (2:ℚ)^(s+1)*(1+16*L)*(2/3:ℚ)^(linearDigits L s) ≤ 1 := by
  let z := s+L+6
  have digit : (2/3:ℚ)^(linearDigits L s) ≤ 1/(2:ℚ)^z := by
    change (2/3:ℚ)^(2*z)≤1/2^z
    rw [pow_mul,←one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (2/3:ℚ)^2≤1/2) z
  have arith : 2^(s+1)*(1+16*L) ≤ (2:ℕ)^z := by
    have split : z=(s+1)+(L+5) := by dsimp only [z]; omega
    rw [split,pow_add 2 (s+1) (L+5),pow_add 2 L 5]
    apply Nat.mul_le_mul_left
    have := two_growth L
    norm_num
    omega
  have big : (2:ℚ)^(s+1)*(1+16*L) ≤ (2:ℚ)^z := by exact_mod_cast arith
  calc
    _ ≤ (2:ℚ)^(s+1)*(1+16*L)*(1/2^z) := mul_le_mul_of_nonneg_left digit (by positivity)
    _ ≤ (2:ℚ)^z*(1/2^z) := mul_le_mul_of_nonneg_right big (by positivity)
    _ = 1 := by field_simp

theorem finite_linear_band (A S N L s P : ℕ)
    (baseLarge : let u := linearDigits L s; (2^u)^(blockWidth u*blockWidth u)*(2^u)≤N)
    (large : P^(2*(linearDigits L s+1))≤N) :
    2^(s+1)*(bandFailures A 1 S N L P).card ≤ N := by
  let u := linearDigits L s
  have hu : 2≤u := by dsimp only [u,linearDigits]; omega
  have count := integer_power_cutoff (A:=A) (R:=1) (by decide) (one_dvd _)
    S N L u P u (by omega) hu baseLarge large
  have half : 1/((2^u:ℕ):ℚ)≤(2/3:ℚ)^u := by
    push_cast
    rw [←one_div_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num : (1/2:ℚ)≤2/3) u
  have err : 1/((2^u:ℕ):ℚ)+8*(L:ℚ)*1*((2/3:ℚ)^u+1/(2^u:ℕ))
      ≤ (1+16*L)*(2/3:ℚ)^u := by
    have times := mul_le_mul_of_nonneg_left half (show 0≤8*(L:ℚ) by positivity)
    linarith only [half,times]
  have ratio := count.trans err
  have pay := linear_budget L s
  have pb : (0:ℚ)<2^(s+1) := by positivity
  have pn : (0:ℚ)<N := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : 0<(2^u)^(blockWidth u*blockWidth u)*(2^u)) baseLarge)
  have bound : (1+16*(L:ℚ))*(2/3:ℚ)^u≤1/2^(s+1) := by
    apply (le_div_iff₀ pb).mpr
    calc
      _ = (2:ℚ)^(s+1)*(1+16*L)*(2/3:ℚ)^u := by ring
      _ ≤ 1 := pay
  have out := (div_le_div_iff₀ pn pb).mp (ratio.trans bound)
  rw [one_mul,mul_comm] at out
  exact_mod_cast out

/-- A fully explicit version with an integer cutoff P and a single interval.
No assumption about the density of parameters in other intervals is required. -/
theorem finite_window (k A s N P : ℕ) (hk : 17≤k) :
    let L := k+1
    let h := 2^s
    let u := linearDigits L s
    let T := 4*h*L
    (2^u)^(blockWidth u*blockWidth u)*(2^u)≤N →
    T^(2*(u+1))≤N → 2*A*T^2≤N → P^(2*(u+1))≤N →
    ∃ E : Finset ℕ, h*E.card≤N ∧ ∀ t∈range N, t∉E →
      let X := A*(N+t)
      k+2≤X → (k+1).factorial^2∣X → ∀ i≤k, ∀ p : ℕ, p.Prime → k<p →
      (p≤P ∨ p^2∣(X-1)-i) → p∣(X-1)-i → windowPass p X (i+1) := by
  intro L h u T size ts ns ps
  let E := bandFailures A 1 N N L (max P T)
  let F := highSquares A N N L T (Nat.sqrt (2*A*N))
  have hp : 0<h := pow_pos (by decide) _
  have tp : 0<T := by dsimp [T,L]; positivity
  have lim : k+1≤T := Nat.le_mul_of_pos_left _ (by positivity)
  have cap : (max P T)^(2*(u+1))≤N := by rcases le_total P T with le|le <;> simp_all only [max_eq_left,max_eq_right]
  have small : 2*h*E.card≤N := by
    have few := finite_linear_band A N N L s (max P T) size cap
    rw [pow_succ,mul_comm _ 2] at few
    exact few
  have sq : (2*h)*F.card≤N := by
    apply large_square_density A L (2*h) (by omega) N T tp
    · dsimp only [T]; ring_nf; rfl
    · convert ns using 1 <;> dsimp only [T] <;> ring
  refine ⟨E∪F,?_,?_⟩
  · have sum := Nat.mul_le_mul_left h (card_union_le E F)
    nlinarith only [small,sq,sum]
  · intro t ht clear
    obtain ⟨offE,offF⟩ := not_or.mp (fun yes => clear (mem_union.mpr yes))
    exact linear_window_pass hk lim ht offE offF

end OMA.PolynomialDigits

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro k hk A s N P
  dsimp only
  intro len first second cap
  obtain ⟨E,small,good⟩ := OMA.PolynomialDigits.finite_window k A s N P hk len first second cap
  refine ⟨E,small,?_⟩
  intro t ht off
  intro big square i hi p hp kp scope hit
  have pass := good t ht off big square i hi p hp kp scope hit
  simpa only [OMA.PolynomialDigits.windowPass,Nat.add_sub_cancel] using pass
