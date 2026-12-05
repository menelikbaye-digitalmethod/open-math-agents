import OMAStatements.S_oeis_a218249
open Finset

namespace ConsecutivePrimePatterns

/-- A progression which excludes every unrequested offset in a finite window
by a fixed proper divisor, while keeping the desired forms locally admissible. -/
theorem force_composites {H : ℕ} {A : Finset ℕ} (hA : ∀ a ∈ A, a ≤ H)
    (localOK : ∀ p : ℕ, p.Prime → ∃ r < p, ∀ a ∈ A, a%p ≠ r) :
    ∃ M C : ℕ, 0 < M ∧
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ a ∈ A, ¬p ∣ M*t+C+a) ∧
      (∀ z ≤ H, z ∉ A → ∀ t : ℕ, ¬Nat.Prime (M*t+C+z)) := by
  let D := (Finset.range (H+1)) \ A
  let q := fun z => Nat.nth Nat.Prime (H+z+2)
  have inf := Nat.infinite_setOfPred_prime
  have hprime (z) : (q z).Prime := Nat.nth_mem_of_infinite inf _
  have large (z) : H < q z := by
    have h : H+z+2 ≤ Nat.nth Nat.Prime (H+z+2) := (Nat.nth_strictMono inf).id_le _
    dsimp only [q]
    omega
  have inj : Function.Injective q := fun a b h => by
    have h' := (Nat.nth_strictMono inf).injective h
    omega
  have pairwise : Set.Pairwise (D : Set ℕ) (Function.onFun Nat.Coprime q) := by
    intro i _ j _ hij
    exact (Nat.coprime_primes (hprime i) (hprime j)).mpr (fun he => hij (inj he))
  let c := Nat.chineseRemainderOfFinset (fun z => q z-z) q D (fun z _ => (hprime z).ne_zero) pairwise
  let M := ∏ z ∈ D, q z
  have hM : 0 < M := Finset.prod_pos fun z _ => (hprime z).pos
  let C := c.val + 2*M
  have qM {z} (hz : z∈D) : q z ∣ M := Finset.dvd_prod_of_mem q hz
  have qC {z} (hz : z∈D) : q z ∣ C+z := by
    have hzH : z ≤ H := by have h := Finset.mem_range.mp (Finset.mem_sdiff.mp hz).1; omega
    have congr := (c.property z hz).add_right z
    have le : z ≤ q z := by have := large z; omega
    rw [Nat.sub_add_cancel le] at congr
    have h := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using congr : (c.val+z)%(q z)=0)
    change q z ∣ c.val+2*M+z
    rw [show c.val+2*M+z=(c.val+z)+2*M by omega]
    exact dvd_add h (dvd_mul_of_dvd_right (qM hz) 2)
  refine ⟨M,C,hM,?_,?_⟩
  · intro p hp
    have : Fact p.Prime := ⟨hp⟩
    by_cases bad : p ∣ M
    · obtain ⟨z,hz,hpq⟩ := (hp.prime.dvd_finsetProd_iff _).1 bad
      have eq := (Nat.prime_dvd_prime_iff_eq hp (hprime z)).1 hpq
      subst p
      refine ⟨0,?_⟩
      intro a ha hd
      simp only [Nat.mul_zero,Nat.zero_add] at hd
      have hc : ((C : ZMod (q z)) + z) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 (qC hz)
      have hc' : ((C : ZMod (q z)) + a) = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).2 hd
      have he : (a : ZMod (q z)) = z := add_left_cancel (hc'.trans hc.symm)
      have he' := (ZMod.natCast_eq_natCast_iff _ _ _).1 he
      have za := Finset.mem_sdiff.mp hz
      have hzH := Finset.mem_range.mp za.1
      have qa := hA a ha
      have qz := large z
      change a%q z=z%q z at he'
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he'
      exact za.2 (he' ▸ ha)
    · obtain ⟨r,hr,avoid⟩ := localOK p hp
      let t : ZMod p := (-(r : ZMod p)-C)/M
      have hm : (M : ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff M p).not.mpr bad
      have hval : ((t.val : ℕ) : ZMod p) = t := ZMod.natCast_zmod_val _
      refine ⟨t.val,?_⟩
      intro a ha hd
      have hcast := (ZMod.natCast_eq_zero_iff (M*t.val+C+a) p).2 hd
      push_cast at hcast
      rw [hval] at hcast
      have he : (M : ZMod p)*t = -r-C := by dsimp only [t]; field_simp
      rw [he] at hcast
      have har : (a : ZMod p)=r := by linear_combination hcast
      have he' := (ZMod.natCast_eq_natCast_iff _ _ _).1 har
      change a%p=r%p at he'
      exact avoid a ha (by rwa [Nat.mod_eq_of_lt hr] at he')
  · intro z hz hout t
    have hzD : z ∈ D := Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega),hout⟩
    have hdvd : q z ∣ M*t+C+z := by
      rw [Nat.add_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (qM hzD) t) (qC hzD)
    have hq : q z ≤ M := Nat.le_of_dvd hM (qM hzD)
    apply Nat.not_prime_of_dvd_of_lt hdvd (hprime z).two_le
    dsimp only [C]
    omega

end ConsecutivePrimePatterns

namespace ConsecutivePrimePatterns

/-- The next prime after an indexed prime, using only primality at the far
endpoint and compositeness of all interior integers. -/
theorem next_index {j q : ℕ} (hq : q.Prime) (hlt : Nat.nth Nat.Prime j < q)
    (empty : ∀ n, Nat.nth Nat.Prime j < n → n < q → ¬n.Prime) :
    Nat.nth Nat.Prime (j+1) = q := by
  have inf := Nat.infinite_setOfPred_prime
  have sm := Nat.nth_strictMono inf
  obtain ⟨l,_,hl⟩ := Nat.exists_lt_card_nth_eq hq
  have hjl : j < l := sm.lt_iff_lt.mp (hl ▸ hlt)
  have bound : Nat.nth Nat.Prime (j+1) ≤ q := hl ▸ sm.monotone (by omega)
  apply Nat.le_antisymm bound
  by_contra! short
  exact empty _ (sm (by omega)) short (Nat.nth_mem_of_infinite inf _)

/-- An increasing list of offsets for which precisely the specified translates
are prime really is a block of consecutive primes, in the same order. -/
theorem consecutive {f : ℕ → ℕ} {B x : ℕ}
    (hinc : StrictMonoOn f (Set.Iic B))
    (prime : ∀ k ≤ B, Nat.Prime (x+f k))
    (exactly : ∀ u ≤ f B, Nat.Prime (x+u) → ∃ k ≤ B, f k = u) :
    ∃ j, ∀ k ≤ B, Nat.nth Nat.Prime (j+k) = x+f k := by
  obtain ⟨j,_,hj⟩ := Nat.exists_lt_card_nth_eq (prime 0 (Nat.zero_le B))
  refine ⟨j,?_⟩
  intro k hk
  induction k with
  | zero => exact hj
  | succ k ih =>
    have hk' : k ≤ B := by omega
    have hi := ih hk'
    have gap := hinc hk' hk (show k<k+1 by omega)
    apply next_index (j := j+k) (prime _ hk) (by rw [hi]; omega)
    intro n hn hn' pp
    rw [hi] at hn
    have htop := hinc.monotoneOn hk (Set.mem_Iic.mpr le_rfl) hk
    let u := n-x
    have eq : x+u=n := by dsimp [u]; omega
    obtain ⟨t,ht,hv⟩ := exactly u (by omega) (eq ▸ pp)
    by_cases small : t ≤ k
    · have := hinc.monotoneOn ht hk' small
      omega
    · have := hinc.monotoneOn hk ht (show k+1≤t by omega)
      omega
end ConsecutivePrimePatterns
open OMA.S_oeis_a218249

namespace Triples

theorem no_gap_two {j : ℕ} (ha : IsStart j) (hb : IsStart (j+2)) : IsStart (j+1) := by
  obtain ⟨h₀,h₁⟩ := ha
  obtain ⟨h₂,_⟩ := hb
  unfold IsStart
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₂ ⊢
  constructor <;> omega

theorem pair_gaps {pos : ℕ → ℕ → ℕ → ℕ}
    (form : ∀ L d k, pos L d k = if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)) {d L : ℕ} (hd : 3 ≤ d) (hL : 20 ≤ L) {k : ℕ} :
    pos L d (k+1) = pos L d k + 6 ↔ k < 2 ∨ d ≤ k := by
  by_cases hk : k < 2
  · simp [form,hk,show k+1<3 by omega,show k<3 by omega,Nat.mul_add]
  by_cases hlast : d ≤ k
  · simp only [form,if_neg (show ¬k+1 < 3 by omega),if_neg (show ¬k+1 < d by omega),
      if_neg (show ¬k < 3 by omega),if_neg (show ¬k < d by omega),hlast,or_true,iff_true]
    rw [show k+1-d = k-d+1 by omega, Nat.mul_add]
    omega
  simp only [hk,hlast,or_self,iff_false]
  by_cases htwo : k=2
  · subst k
    by_cases hthree : 3 < d
    · simp [form,hthree]; omega
    · have := (show d=3 by omega)
      subst d
      simp [form]; omega
  · have hk' : 3 ≤ k := by omega
    by_cases hnext : k+1<d
    · simp [form,show ¬ k+1<3 by omega,show ¬k<3 by omega,hnext,show k<d by omega,Nat.mul_add]
      omega
    · have hh : d=k+1 := by omega
      subst d
      simp [form,show ¬ k+1<3 by omega,show ¬k<3 by omega,Nat.mul_add]
      omega

theorem start_in_pattern {pos : ℕ → ℕ → ℕ → ℕ}
    (form : ∀ L d k, pos L d k = if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)) {j d L base : ℕ} (hd : 3 ≤ d) (hL : 20 ≤ L)
    (h : ∀ k ≤ d+2, Nat.nth Nat.Prime (j+k) = base + pos L d k) {k : ℕ} (hk : k ≤ d) :
    IsStart (j+k) ↔ k=0 ∨ k=d := by
  unfold IsStart
  rw [Nat.add_assoc j k 1,Nat.add_assoc j k 2,h k (by omega),h (k+1) (by omega),
    h (k+2) (by omega)]
  have h₁ := @pair_gaps pos form d L hd hL k
  have h₂ := @pair_gaps pos form d L hd hL (k+1)
  rw [show k+1+1=k+2 by omega] at h₂
  omega

theorem gap_of_pattern {pos : ℕ → ℕ → ℕ → ℕ}
    (form : ∀ L d k, pos L d k = if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)) {j d L base : ℕ} (hd : 3 ≤ d) (hL : 20 ≤ L)
    (h : ∀ k ≤ d+2, Nat.nth Nat.Prime (j+k) = base+pos L d k) :
    IsStart j ∧ IsStart (j+d) ∧ ∀ i, j < i → i < j+d → ¬IsStart i := by
  refine ⟨?_, (start_in_pattern form hd hL h le_rfl).2 (Or.inr rfl),?_⟩
  · simpa using (start_in_pattern form hd hL h (Nat.zero_le d)).2 (Or.inl rfl)
  · intro i hlo hhi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hlo.le
    rw [start_in_pattern form hd hL h (by omega)]
    omega

private theorem missing {S : Finset ℕ} {p : ℕ} (h : S.card < p) :
    ∃ r < p, r ∉ S := by
  by_contra! hall
  have sub : Finset.range p ⊆ S := fun _ hx => hall _ (Finset.mem_range.mp hx)
  have hc := Finset.card_le_card sub
  simp at hc
  omega

private theorem small_residues {pos : ℕ → ℕ → ℕ → ℕ}
    (form : ∀ L d k, pos L d k = if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)) {p d L k : ℕ} (hL : p ∣ L) (hk : k ≤ d+2) :
    ∃ t ∈ ({0,6,12} : Finset ℕ), pos L d k % p = t % p := by
  obtain ⟨c,rfl⟩ := hL
  rw [form]
  split
  · rename_i h
    interval_cases k <;> first | exact ⟨0,by simp,rfl⟩ | exact ⟨6,by simp,rfl⟩ | exact ⟨12,by simp,rfl⟩
  · split
    · exact ⟨0,by simp,by simp [Nat.mul_assoc]⟩
    · have he : k-d=0 ∨ k-d=1 ∨ k-d=2 := by omega
      rcases he with he | he | he
      · exact ⟨0,by simp,by simp [he,Nat.mul_assoc]⟩
      · exact ⟨6,by simp,by simp [he,Nat.mul_assoc,Nat.add_mod]⟩
      · exact ⟨12,by simp,by simp [he,Nat.mul_assoc,Nat.add_mod]⟩

/-- These offsets miss a residue modulo every prime, including the small
primes where a cardinality bound on the full constellation would fail. -/
theorem admissible {pos : ℕ → ℕ → ℕ → ℕ}
    (form : ∀ L d k, pos L d k = if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)) {d L : ℕ} (hL : (d+3).factorial ∣ L) (p : ℕ) (hp : p.Prime) :
    ∃ r < p, ∀ k < d+3, pos L d k % p ≠ r := by
  by_cases hlarge : d+3 < p
  · let S := (Finset.range (d+3)).image (fun k => pos L d k % p)
    have hcard : S.card < p := lt_of_le_of_lt (le_trans Finset.card_image_le (by simp)) hlarge
    obtain ⟨r,hr,hm⟩ := missing hcard
    refine ⟨r,hr,?_⟩
    intro k hk he
    exact hm (he ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk))
  · have hpL := (Nat.dvd_factorial hp.pos (by omega : p ≤ d+3)).trans hL
    by_cases hsmall : p ≤ 3
    · refine ⟨1, hp.one_lt, ?_⟩
      intro k hk
      obtain ⟨t,ht,he⟩ := small_residues form hpL (by omega : k ≤ d+2)
      have casesP : p=2 ∨ p=3 := by have := hp.two_le; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases casesP with rfl | rfl <;> rcases ht with rfl | rfl | rfl <;> omega
    · let S := ({0,6,12} : Finset ℕ).image (fun t => t%p)
      have hc : S.card < p := lt_of_le_of_lt (le_trans Finset.card_image_le (by decide : ({0,6,12} : Finset ℕ).card ≤ 3)) (by omega)
      obtain ⟨r,hr,hm⟩ := missing hc
      refine ⟨r,hr,?_⟩
      intro k hk he
      obtain ⟨t,ht,he'⟩ := small_residues form hpL (by omega : k ≤ d+2)
      exact hm ((he'.symm.trans he) ▸ Finset.mem_image_of_mem _ ht)

end Triples

namespace ConsecutivePrimePatterns
open Finset

theorem transfer {B : ℕ} {f : ℕ → ℕ} (sm : StrictMonoOn f (Set.Iic B))
    (adm : ∀ p : ℕ, p.Prime → ∃ r < p, ∀ k ≤ B, f k % p ≠ r)
    (family : ∀ M C : ℕ, 0 < M →
      (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ k ≤ B, ¬p ∣ M*t+C+f k) →
      ∀ T : ℕ, ∃ t > T, ∀ k ≤ B, Nat.Prime (M*t+C+f k)) (J : ℕ) :
    ∃ j > J, ∃ x, ∀ k ≤ B, Nat.nth Nat.Prime (j+k) = x+f k := by
  let A := (Finset.range (B+1)).image f
  have hA {z} : z ∈ A ↔ ∃ k ≤ B, f k=z := by simp [A]
  have bounded : ∀ z ∈ A, z ≤ f B := by
    rintro z hz
    obtain ⟨k,hk,rfl⟩ := hA.mp hz
    exact sm.monotoneOn hk (Set.mem_Iic.mpr le_rfl) hk
  obtain ⟨M,C,hM,ok,ex⟩ := force_composites bounded (by
    intro p hp
    obtain ⟨r,hr,h⟩ := adm p hp
    refine ⟨r,hr,?_⟩
    intro z hz
    obtain ⟨k,hk,rfl⟩ := hA.mp hz
    exact h k hk)
  have ok' (p) (hp : Nat.Prime p) : ∃ t, ∀ k ≤ B, ¬p ∣ M*t+C+f k := by
    obtain ⟨t,ht⟩ := ok p hp
    exact ⟨t,fun k hk => ht _ (hA.mpr ⟨k,hk,rfl⟩)⟩
  obtain ⟨t,ht,hp⟩ := family M C hM ok' (Nat.nth Nat.Prime J)
  obtain ⟨j,hj⟩ := consecutive sm hp (by
    intro z hz hprime
    apply hA.mp
    by_contra hn
    exact ex z hz hn t hprime)
  have h₀ := hj 0 (Nat.zero_le B)
  have large := Nat.le_mul_of_pos_left t hM
  have lt : Nat.nth Nat.Prime J < Nat.nth Nat.Prime j := by simp only [Nat.add_zero] at h₀; omega
  exact ⟨j,(Nat.nth_strictMono Nat.infinite_setOfPred_prime).lt_iff_lt.mp lt,M*t+C,hj⟩

end ConsecutivePrimePatterns
namespace Triples

theorem increasing {pos : ℕ → ℕ → ℕ → ℕ}
    (form : ∀ L d k, pos L d k = if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)) {d L : ℕ} (hd : 3 ≤ d) (hL : 20 ≤ L) :
    StrictMono (pos L d) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases h : k<2 ∨ d≤k
  · have hh := (pair_gaps form hd hL).2 h
    omega
  push Not at h
  by_cases h₂ : k=2
  · subst k
    by_cases h₃ : 3 < d
    · simp [form,h₃]; omega
    · have := (show d=3 by omega)
      subst d
      simp [form]; omega
  · by_cases hnext : k+1<d
    · simp [form,show ¬ k+1<3 by omega,show ¬k<3 by omega,hnext,show k<d by omega,Nat.mul_add]
      omega
    · have hh : d=k+1 := by omega
      subst d
      simp [form,show ¬ k+1<3 by omega,show ¬k<3 by omega,Nat.mul_add]
      omega

theorem quad_admissible (p : ℕ) (hp : p.Prime) :
    ∃ r < p, ∀ k ≤ 3, (6*k)%p ≠ r := by
  by_cases h : 4 < p
  · let S := (Finset.range 4).image (fun k : ℕ => (6*k)%p)
    have hc : S.card < p := lt_of_le_of_lt (le_trans Finset.card_image_le (by simp)) h
    obtain ⟨r,hr,hm⟩ := missing hc
    refine ⟨r,hr,?_⟩
    intro k hk he
    exact hm (he ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  · have h₂ := hp.two_le
    have hn : p≠4 := by rintro rfl; norm_num at hp
    have he : p=2 ∨ p=3 := by omega
    refine ⟨1,hp.one_lt,?_⟩
    intro k _
    rcases he with rfl | rfl <;> omega

end Triples
namespace OMA.R_oeis_a218249_R1
open OMA.S_oeis_a218249

/-- The prime quadruplet at offsets 0, 6, 12, 18 occurs arbitrarily far
along every arithmetic progression with no local obstruction. -/
def H1 : Prop := ∀ M C : ℕ, 0 < M →
  (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ k ≤ 3, ¬p ∣ M*t+C+6*k) →
  ∀ T : ℕ, ∃ t > T, ∀ k ≤ 3, Nat.Prime (M*t+C+6*k)

/-- Two such six-spaced triples separated by isolated offsets. Only simultaneous
primality is required, on progressions with no local obstruction. -/
def H2 : Prop := ∀ d : ℕ, 3 ≤ d →
  let L := 20*(d+3).factorial
  let f := fun k : ℕ => if k < 3 then 6*k else if k < d then L*k else L*d+6*(k-d)
  ∀ M C : ℕ, 0 < M →
    (∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ k ≤ d+2, ¬p ∣ M*t+C+f k) →
    ∀ T : ℕ, ∃ t > T, ∀ k ≤ d+2, Nat.Prime (M*t+C+f k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218249.main := by
  intro h₁ h₂ d hd hne
  apply Set.infinite_of_forall_exists_gt
  intro J
  by_cases h : d=1
  · subst d
    obtain ⟨j,hj,x,h⟩ := ConsecutivePrimePatterns.transfer (f := fun k => 6*k)
      (by intro i hi k hk h; dsimp; omega) Triples.quad_admissible h₁ J
    have ha := h 0 (by decide)
    have hb := h 1 (by decide)
    have hc := h 2 (by decide)
    have hd := h 3 (by decide)
    simp only [Nat.add_zero,Nat.mul_zero,Nat.reduceMul] at ha hb hc hd
    refine ⟨j,⟨?_,?_,by omega⟩,hj⟩
    · unfold IsStart
      constructor <;> omega
    · unfold IsStart
      simp only [Nat.add_assoc,Nat.reduceAdd]
      constructor <;> omega
  · have hd' : 3 ≤ d := by omega
    let L := 20*(d+3).factorial
    have hL : 20 ≤ L := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
    let pos := fun (l a k : ℕ) => if k<3 then 6*k else if k<a then l*k else l*a+6*(k-a)
    have form (l a k : ℕ) : pos l a k = (if k<3 then 6*k else if k<a then l*k else l*a+6*(k-a)) := rfl
    have adm (p : ℕ) (hp : p.Prime) : ∃ r < p, ∀ k ≤ d+2, pos L d k % p ≠ r := by
      obtain ⟨r,hr,hh⟩ := Triples.admissible form (d:=d) (L:=L) (dvd_mul_left _ _) p hp
      exact ⟨r,hr,fun k hk => hh k (by omega)⟩
    obtain ⟨j,hj,x,hx⟩ := ConsecutivePrimePatterns.transfer
      ((Triples.increasing form hd' hL).strictMonoOn _) adm (h₂ d hd') J
    exact ⟨j,Triples.gap_of_pattern form hd' hL hx,hj⟩

/-- Dickson's conjecture for linear forms implies the full registered gap
conjecture. Its admissibility premise is written in its product form. -/
theorem of_dickson
    (D : ∀ (s : ℕ) (a b : Fin s → ℕ), (∀ i, 0 < a i) →
      (∀ p : ℕ, p.Prime → ∃ x : ℕ, ¬ p ∣ ∏ i, (a i*x+b i)) →
      Set.Infinite {x : ℕ | ∀ i, (a i*x+b i).Prime}) :
    type_of% @OMA.S_oeis_a218249.main := by
  have specialize (B : ℕ) (f : ℕ → ℕ) (M C : ℕ) (hM : 0 < M)
      (adm : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ k ≤ B, ¬p ∣ M*t+C+f k) (T : ℕ) :
      ∃ t > T, ∀ k ≤ B, Nat.Prime (M*t+C+f k) := by
    have hinf := D (B+1) (fun _ => M) (fun j => C+f j) (fun _ => hM) (by
      intro p hp
      obtain ⟨t,ht⟩ := adm p hp
      refine ⟨t,?_⟩
      intro hd
      obtain ⟨i,_,hi⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
      exact ht i (by have := i.isLt; omega) (by simpa only [Nat.add_assoc] using hi))
    obtain ⟨t,ht,hgt⟩ := hinf.exists_gt T
    refine ⟨t,hgt,?_⟩
    intro k hk
    simpa only [Nat.add_assoc] using ht ⟨k,by omega⟩
  apply main
  · exact specialize 3 (fun k => 6*k)
  · intro d _
    exact specialize (d+2) _

end OMA.R_oeis_a218249_R1
