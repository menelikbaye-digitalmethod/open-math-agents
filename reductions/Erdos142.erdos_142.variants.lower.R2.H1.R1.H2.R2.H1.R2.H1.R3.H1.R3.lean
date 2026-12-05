import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3

/-!
# Simultaneous prime windows for lattice-chart extraction

Write T for the number of positive three-term progressions in A and T_p for
those whose difference is divisible by p. Let M be the primes Q < p ≤ 2Q
and let d be the size of an extremal three-term-progression-free set in [1,s].

One interval pattern supplies a cyclic pattern of size d at every modulus in M
when 2s ≤ Q. Across all translates modulo p, each point is selected d times,
and each of the T_p exceptional triples is charged d times. Cubic selection
produces a nonempty subset and the required chart at cost K whenever
p² (|A|+T_p) ≤ K N d². If each spacing is divisible by at most L of the
moduli, summing the exceptions gives the sufficient condition
(2Q)² (|M| |A|+L T) ≤ K N d² |M|. A product of distinct coprime divisors
of a positive spacing divides that spacing. Thus N ≤ 2Q^(L+1) guarantees
the stated incidence multiplicity for all progressions in [1,N].

In the reduction, s is floor(Q/2) and N ≤ 2Q², so distinct primes in the
same window have disjoint exception sets. A window is
eligible when (2Q)² |A| ≤ N d². If any eligible window or an individual
prime fails the stated lower bound for its triple count, the chart exists
with K=2. The first child treats inputs with no eligible window. The second
treats inputs for which every eligible window and each of its primes forces
the indicated triple abundance. The original target implies both children.

The squared-norm-one indicator, interval extremizer and progression
unpacking follow @pmcao's #50785. The shift double count follows
@Rexarrior's #42668. The divisible-step observation also appears in
@pmcao's #49105, where the obstruction is a disjoint packing at one modulus.
The original high-energy chart was registered by @mushfique-dgist in #44126.
-/

open Finset

namespace OMA.ModulusAveraging

/-- Cubic selection with coincident point and exceptional-triple retention rates. -/
theorem select_quotient {ι : Type*} (S : Finset ι) (b e : ι → ℕ)
    {a d T K N : ℕ} (aPos : 0<a) (dPos : 0<d)
    (mass : ∑ i ∈ S, b i = a*d) (charge : ∑ i ∈ S, e i ≤ T*d)
    (budget : S.card^2*(a+T) ≤ K*N*d^2) :
    ∃ i ∈ S, 0<b i ∧ a^3*(b i+e i) ≤ K*N*(b i)^3 := by
  classical
  have hj := pow_sum_le_card_mul_sum_pow (s := S) (f := b) (fun i _ => Nat.zero_le (b i)) 2
  change (∑ i ∈ S, b i)^3 ≤ S.card^2*∑ i ∈ S, (b i)^3 at hj
  rw [mass] at hj
  obtain ⟨j,hjS,hpos⟩ : ∃ j ∈ S, 0<b j := by
    by_contra! zero
    have hz : ∑ i ∈ S,b i=0 := sum_eq_zero (fun i hi => Nat.eq_zero_of_le_zero (zero i hi))
    have h := Nat.mul_pos aPos dPos
    omega
  by_contra! bad
  have each (i) (hi : i∈S) : K*N*(b i)^3 ≤ a^3*(b i+e i) := by
    by_cases pos : 0<b i
    · exact (bad i hi pos).le
    · simp [Nat.eq_zero_of_not_pos pos]
  have total := sum_lt_sum each ⟨j,hjS,bad j hjS hpos⟩
  rw [←mul_sum,←mul_sum,sum_add_distrib,mass] at total
  have upper := Nat.mul_le_mul_left (a^3) (Nat.add_le_add_left charge (a*d))
  have step := lt_of_lt_of_le total upper
  have sPos := card_pos.mpr ⟨j,hjS⟩
  have strict := Nat.mul_lt_mul_of_pos_left step (pow_pos sPos 2)
  have lower := Nat.mul_le_mul_left (K*N) hj
  have top := Nat.mul_le_mul_left (a^3*d) budget
  nlinarith only [lower,strict,top]

/-- The translation incidences of a fixed cyclic pattern count each input exactly |D| times.
The translate double count is also used in the reflection-collision sibling. -/
theorem translation_mass {α G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Finset α) (D : Finset G) (f : α→G) :
    ∑ g : G,(A.filter (fun a => f a+g∈D)).card = A.card*D.card := by
  classical
  have fiber (a : α) : ((univ:Finset G).filter (fun g => f a+g∈D)).card=D.card := by
    apply Finset.card_nbij' (fun g => f a+g) (fun d => -f a+d)
    · intro g hg
      exact (mem_filter.mp hg).2
    · intro d hd
      exact mem_filter.mpr ⟨mem_univ _,by simpa using hd⟩
    · intro g _
      simp
    · intro d _
      simp
  calc
    _ = ∑ a ∈ A, ((univ:Finset G).filter (fun g => f a+g∈D)).card := by
      simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ = _ := by simp [fiber]

theorem cyclic_chart_cost {m N K : ℕ} [NeZero m] (A : Finset ℕ)
    (hA : A ⊆ Icc 1 N) (an : A.Nonempty) (D : Finset (ZMod m)) (dn : D.Nonempty)
    (free : ThreeAPFree (D : Set (ZMod m)))
    (budget : m^2*(A.card+((A ×ˢ Icc 1 N).filter (fun p =>
      p.1+p.2∈A ∧ p.1+2*p.2∈A ∧ m∣p.2)).card) ≤ K*N*D.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ E : Finset (ℕ×ℕ),
      (∀ a t, 0<t → a∈B → a+t∈B → a+2*t∈B → (a,t)∈E) ∧
      A.card^3*(B.card+E.card) ≤ K*N*B.card^3 := by
  classical
  let F := (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧ m∣p.2)
  let B := fun g : ZMod m => A.filter (fun a : ℕ => (a:ZMod m)+g∈D)
  let E := fun g : ZMod m => F.filter (fun p => (p.1:ZMod m)+g∈D)
  have pop : ∑ g : ZMod m,(B g).card=A.card*D.card := translation_mass A D _
  have tri : ∑ g : ZMod m,(E g).card=F.card*D.card := translation_mass F D _
  obtain ⟨g,_,bpos,price⟩ := select_quotient (univ : Finset (ZMod m))
    (fun g => (B g).card) (fun g => (E g).card) (card_pos.mpr an) (card_pos.mpr dn) pop tri.le
    (by simpa only [card_univ,ZMod.card,F] using budget)
  have sub : B g ⊆ A := filter_subset _ _
  refine ⟨B g,sub,card_pos.mp bpos,E g,?_,price⟩
  intro a t tpos ha hb hc
  have entered (x) (hx:x∈B g) : (x:ZMod m)+g∈D := (mem_filter.mp hx).2
  have equal := free (entered a ha) (entered (a+t) hb) (entered (a+2*t) hc) (by
    push_cast
    ring)
  have residue : (a:ZMod m)=((a+t:ℕ):ZMod m) := add_right_cancel equal
  have div : m∣t := by simpa [Nat.cast_add,ZMod.natCast_eq_zero_iff] using residue
  have top := (mem_Icc.mp (hA (sub hc))).2
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨sub ha,mem_Icc.mpr ⟨by omega,by omega⟩⟩,sub hb,sub hc,div⟩,entered a ha⟩

theorem sum_modulus_counts (M : Finset ℕ) (F : Finset (ℕ×ℕ)) (L : ℕ)
    (overlap : ∀ p∈F,(M.filter (fun m => m∣p.2)).card≤L) :
    ∑ m∈M,(F.filter (fun p => m∣p.2)).card ≤ L*F.card := by
  classical
  calc
    _ = ∑ p∈F,(M.filter (fun m => m∣p.2)).card := by
      simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _p∈F,L := sum_le_sum overlap
    _ = _ := by simp [Nat.mul_comm]

theorem choose_modulus (M : Finset ℕ) (parts : ℕ→ℕ)
    {a c L T K N : ℕ} (mn : M.Nonempty) (mass : ∑ m∈M,parts m≤L*T)
    (budget : c^2*(M.card*a+L*T)≤K*N*M.card) :
    ∃ m∈M,c^2*(a+parts m)≤K*N := by
  by_contra! bad
  have total := sum_lt_sum_of_nonempty mn bad
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at total
  have smaller := Nat.mul_le_mul_left (c^2) (Nat.add_le_add_left mass (M.card*a))
  nlinarith only [total,smaller,budget]

/-- Different coprime moduli whose pairwise products are at least N/2 cannot both
divide a positive spacing of a 3-AP in [1,N]. -/
theorem single_divisor_for_large_products (M : Finset ℕ) {T N : ℕ}
    (large : (M:Set ℕ).Pairwise (fun m n => m.Coprime n ∧ N≤2*(m*n)))
    (pos : 0<T) (fits : 2*T<N) :
    (M.filter (fun m => m∣T)).card≤1 := by
  classical
  apply card_le_one.mpr
  intro p hp r hr
  obtain ⟨pm,pd⟩ := mem_filter.mp hp
  obtain ⟨rm,rd⟩ := mem_filter.mp hr
  by_contra ne
  obtain ⟨cop,h⟩ := large pm rm ne
  have dv := cop.mul_dvd_of_dvd_of_dvd pd rd
  have lim := Nat.le_of_dvd pos dv
  omega

theorem chart_cost_of_family {A : Finset ℕ} {N K b c L : ℕ} (M : Finset ℕ)
    (bpos : 0<b)
    (hA : A ⊆ Icc 1 N) (an : A.Nonempty) (mn : M.Nonempty)
    (seeds : ∀ m∈M, 0 < m ∧ ∃ D : Finset (ZMod m), D.Nonempty ∧
      ThreeAPFree (D : Set (ZMod m)) ∧ m*b≤c*D.card)
    (overlap : ∀ p ∈ (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A),
      (M.filter (fun m => m∣p.2)).card≤L)
    (budget : c^2*(M.card*A.card+L*((A ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card)≤K*N*b^2*M.card) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ E : Finset (ℕ×ℕ),
      (∀ a t, 0<t → a∈B → a+t∈B → a+2*t∈B → (a,t)∈E) ∧
      A.card^3*(B.card+E.card)≤K*N*B.card^3 := by
  classical
  let F := (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)
  let T := fun m : ℕ => (F.filter (fun p => m∣p.2)).card
  have tot : ∑ m∈M,T m ≤ L*F.card := sum_modulus_counts M F L overlap
  obtain ⟨m,mm,cheap⟩ := choose_modulus M T (K:=K) (N:=N*b^2) mn tot (by simpa only [Nat.mul_assoc] using budget)
  obtain ⟨mpos,D,dn,free,den⟩ := seeds m mm
  let : NeZero m := ⟨mpos.ne'⟩
  have cal : m^2*(A.card+T m)≤K*N*D.card^2 := by
    apply Nat.le_of_mul_le_mul_left (c := b^2) _ (pow_pos bpos 2)
    calc
      _ = (m*b)^2*(A.card+T m) := by ring
      _ ≤ (c*D.card)^2*(A.card+T m) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left den 2)
      _ = D.card^2*(c^2*(A.card+T m)) := by ring
      _ ≤ D.card^2*(K*(N*b^2)) := Nat.mul_le_mul_left _ cheap
      _ = _ := by ring
  apply cyclic_chart_cost A hA an D dn free
  have eq : F.filter (fun p => m∣p.2) = (A ×ˢ Icc 1 N).filter
      (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A ∧ m∣p.2) := by
    ext p
    simp only [F,mem_filter,and_assoc]
  simpa only [T,eq] using cal

theorem common_divisors_product (S : Finset ℕ) {t : ℕ}
    (cop : (S : Set ℕ).Pairwise Nat.Coprime) (div : ∀ m∈S,m∣t) :
    (∏ m∈S,m)∣t := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m S hm ih =>
    rw [prod_insert hm]
    have sub : S ⊆ insert m S := subset_insert _ _
    have first : m.Coprime (∏ r∈S,r) := Nat.coprime_prod_right_iff.mpr (by
      intro r hr
      exact cop (mem_insert_self _ _) (sub hr) (fun eq => hm (eq ▸ hr)))
    exact first.mul_dvd_of_dvd_of_dvd (div m (mem_insert_self _ _))
      (ih (fun _ hi _ hj ne => cop (sub hi) (sub hj) ne) (fun r hr => div r (sub hr)))

theorem divisor_count_of_scale {M : Finset ℕ} {Q L N t : ℕ}
    (cop : (M:Set ℕ).Pairwise Nat.Coprime) (floor : ∀ m∈M,Q≤ m)
    (qpos : 0<Q) (scale : N≤2*Q^(L+1)) (pos : 0<t) (fits : 2*t<N) :
    (M.filter (fun m => m∣t)).card≤L := by
  classical
  let S := M.filter (fun m => m∣t)
  have sub : S⊆M := filter_subset _ _
  have bound : Q^S.card ≤ ∏ m∈S,m := calc
    _ = ∏ _m∈S,Q := by simp
    _ ≤ _ := prod_le_prod' (fun m hm => floor m (sub hm))
  have dvd := common_divisors_product S (fun _ hi _ hj ne => cop (sub hi) (sub hj) ne)
    (fun m hm => (mem_filter.mp hm).2)
  change S.card≤L
  by_contra! too
  have lower := Nat.pow_le_pow_right qpos (show L+1≤S.card by omega)
  have upper := bound.trans (Nat.le_of_dvd pos dvd)
  omega

theorem cyclic_seed_of_interval {m s : ℕ} (D : Finset ℕ) (inside : D ⊆ Icc 1 s)
    (free : ∀ a t : ℕ, 0<t → a∈D → a+t∈D → a+2*t∈D → False) (fits : 2*s < m) :
    ((D.image (fun x : ℕ => (x:ZMod m))).card=D.card) ∧
    ThreeAPFree (D.image (fun x : ℕ => (x:ZMod m)) : Set (ZMod m)) := by
  classical
  have within {x} (hx:x∈D) := (mem_Icc.mp (inside hx)).2
  constructor
  · apply card_image_of_injOn
    intro x hx y hy eq
    rw [ZMod.natCast_eq_natCast_iff'] at eq
    rw [Nat.mod_eq_of_lt (show x< m by have := within hx; omega),
      Nat.mod_eq_of_lt (show y< m by have := within hy; omega)] at eq
    exact eq
  · intro x hx y hy z hz eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    have e : ((u+w:ℕ):ZMod m)=((v+v:ℕ):ZMod m) := by simpa only [Nat.cast_add] using eq
    rw [ZMod.natCast_eq_natCast_iff'] at e
    have hu' := within hu
    have hv' := within hv
    have hw' := within hw
    rw [Nat.mod_eq_of_lt (show u+w< m by omega),Nat.mod_eq_of_lt (show v+v< m by omega)] at e
    have same : u=v := by
      rcases lt_trichotomy u v with lt|eq|gt
      · exact (free u (v-u) (by omega) hu (by simpa only [show u+(v-u)=v by omega] using hv)
          (by simpa only [show u+2*(v-u)=w by omega] using hw)).elim
      · exact eq
      · exact (free w (v-w) (by omega) hw (by simpa only [show w+(v-w)=v by omega] using hv)
          (by simpa only [show w+2*(v-w)=u by omega] using hu)).elim
    rw [same]

theorem prime_window_cost {Q L N K s : ℕ} {A D : Finset ℕ}
    (aSub : A⊆Icc 1 N) (an : A.Nonempty) (dSub : D⊆Icc 1 s) (dn : D.Nonempty)
    (no : ∀ a t : ℕ, 0<t → a∈D → a+t∈D → a+2*t∈D → False)
    (qpos : 0<Q) (fits : 2*s≤Q) (scale : N≤2*Q^(L+1))
    (budget : let M := (Icc (Q+1) (2*Q)).filter Nat.Prime
      (2*Q)^2*(M.card*A.card+L*((A ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card) ≤ K*N*D.card^2*M.card) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ E : Finset (ℕ×ℕ),
      (∀ a t, 0<t → a∈B → a+t∈B → a+2*t∈B → (a,t)∈E) ∧
      A.card^3*(B.card+E.card)≤K*N*B.card^3 := by
  classical
  let M := (Icc (Q+1) (2*Q)).filter Nat.Prime
  obtain ⟨p,pp,plo,phi⟩ := Nat.exists_prime_lt_and_le_two_mul Q qpos.ne'
  have mn : M.Nonempty := ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,phi⟩,pp⟩⟩
  have floor (m) (mm:m∈M) : Q≤ m := (mem_Icc.mp (mem_filter.mp mm).1).1.trans' (by omega)
  have cop : (M:Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy ne
    exact (Nat.coprime_primes (mem_filter.mp hx).2 (mem_filter.mp hy).2).mpr ne
  apply chart_cost_of_family (b:=D.card) (c:=2*Q) (L:=L) M (card_pos.mpr dn) aSub an mn _ _ budget
  · intro m mm
    have lop := (mem_Icc.mp (mem_filter.mp mm).1).1
    have hip := (mem_Icc.mp (mem_filter.mp mm).1).2
    have res := cyclic_seed_of_interval D dSub no (show 2*s < m by omega)
    exact ⟨by omega,D.image (fun x : ℕ => (x:ZMod m)),dn.image _,res.2,by
      rw [res.1]
      exact Nat.mul_le_mul_right _ hip⟩
  · intro z hz
    have ha := mem_Icc.mp (aSub (mem_product.mp (mem_filter.mp hz).1).1)
    have ht := mem_Icc.mp (mem_product.mp (mem_filter.mp hz).1).2
    have hc := mem_Icc.mp (aSub (mem_filter.mp hz).2.2)
    exact divisor_count_of_scale cop floor qpos scale (by omega) (by omega)

/- The indicator embedding, interval extremizer, and progression unpacking come from
@pmcao's reduction #50785. The cubic incidence estimate and the prime-window argument
are proved above. -/

lemma unit_sphere_model {N : ℕ} {B : Finset ℕ} (E : Finset (ℕ × ℕ))
    (hBsub : B ⊆ Finset.Icc 1 N) (hBne : B.Nonempty)
    (hcover : ∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B → (a, t) ∈ E) :
    ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      (B.image (fun x => ∑ i, (φ x i) ^ 2)).card = 1 := by
  classical
  let φ : ℕ → Fin N → ℤ := fun x i => if i.val + 1 = x then 1 else 0
  have hnorm : ∀ x ∈ B, (∑ i : Fin N, (φ x i) ^ 2) = 1 := by
    intro x hx
    have hxI := Finset.mem_Icc.mp (hBsub hx)
    have hlt : x - 1 < N := by omega
    rw [Finset.sum_eq_single ⟨x - 1, hlt⟩]
    · dsimp only [φ]
      rw [if_pos (by omega)]
      norm_num
    · intro i _ hi
      have hne : i.val + 1 ≠ x := by
        intro heq
        apply hi
        ext
        dsimp only
        omega
      dsimp only [φ]
      rw [if_neg hne]
      norm_num
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  refine ⟨N, φ, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hxI := Finset.mem_Icc.mp (hBsub hx)
    have hlt : x - 1 < N := by omega
    have hev := congrFun hxy ⟨x - 1, hlt⟩
    dsimp only [φ] at hev
    rw [if_pos (by omega)] at hev
    split_ifs at hev with hy_eq
    · omega
    · norm_num at hev
  · intro a t ht h0 h1 h2 _
    exact hcover a t ht h0 h1 h2
  · have himg : B.image (fun x => ∑ i : Fin N, (φ x i) ^ 2) = {1} := by
      ext z
      rw [Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hnorm x hx
      · rintro rfl
        obtain ⟨x, hx⟩ := hBne
        exact ⟨x, hx, hnorm x hx⟩
    rw [himg, Finset.card_singleton]

lemma exists_max_ap3_free (N : ℕ) :
    ∃ D : Finset ℕ, D ⊆ Finset.Icc 1 N ∧ (D : Set ℕ).IsAPOfLengthFree 3 ∧
      D.card = Erdos142.r 3 N := by
  classical
  let C : Set ℕ := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree 3, S.card = m}
  have hz : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro S hs hap
    have he : S = ∅ := Set.subset_empty_iff.mp (by simpa using hs)
    subst S
    obtain ⟨_, _, hc, _⟩ := hap
    simp at hc
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, -, rfl⟩
    simpa using Finset.card_le_card hS
  obtain ⟨D, hDsub, hDfree, hDcard⟩ := Nat.sSup_mem ⟨0, hz⟩ hb
  exact ⟨D, hDsub, hDfree, hDcard⟩

lemma no_ap3_of_free {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 3)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 3).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (3 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 3 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi3 : i < 3 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
  have hk : (1 : ℕ∞) < (3 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

/-- A numerical sufficient condition which uses only |A|, its positive progression
count, the prime population in (Q,2Q], and the ordinary interval extremum r₃(s). -/
theorem prime_window_lattice_model {Q L N K s : ℕ} {A : Finset ℕ}
    (aSub : A⊆Icc 1 N) (an : A.Nonempty) (qpos : 0<Q)
    (fits : 2*s≤Q) (scale : N≤2*Q^(L+1))
    (budget : let M := (Icc (Q+1) (2*Q)).filter Nat.Prime
      (2*Q)^2*(M.card*A.card+L*((A ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card) ≤ K*N*(Erdos142.r 3 s)^2*M.card) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ→Fin d→ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i,φ a i+φ (a+2*t) i=2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3*((B.image (fun x => ∑ i,(φ x i)^2)).card)^2*(B.card+E.card)
        ≤ K*N*B.card^3 := by
  classical
  let M := (Icc (Q+1) (2*Q)).filter Nat.Prime
  let F := (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)
  obtain ⟨p,pr,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul Q qpos.ne'
  have mn : M.Nonempty := ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hi⟩,pr⟩⟩
  obtain ⟨D,dSub,free,exactCard⟩ := exists_max_ap3_free s
  change (2*Q)^2*(M.card*A.card+L*F.card)≤K*N*(Erdos142.r 3 s)^2*M.card at budget
  rw [←exactCard] at budget
  have dn : D.Nonempty := by
    apply card_pos.mp
    by_contra! zero
    have z := Nat.eq_zero_of_le_zero zero
    rw [z] at budget
    have aPos := card_pos.mpr an
    have mPos := card_pos.mpr mn
    have positive : 0<(2*Q)^2*(M.card*A.card+L*F.card) := by positivity
    simp only [zero_pow (by decide : 2≠0),Nat.mul_zero,Nat.zero_mul] at budget
    omega
  have no := fun a t ht ha hb hc => no_ap3_of_free free (u:=a) (t:=t) ht ha hb hc
  obtain ⟨B,ba,bn,E,cover,cheap⟩ := prime_window_cost aSub an dSub dn no qpos fits scale budget
  obtain ⟨d,φ,inj,pairs,palette⟩ := unit_sphere_model E (ba.trans aSub) bn cover
  exact ⟨B,ba,bn,d,φ,E,inj,pairs,by simpa only [palette,one_pow,Nat.mul_one] using cheap⟩

theorem interval_modulus_lattice_model {p N K s : ℕ} {A : Finset ℕ}
    (aSub : A⊆Icc 1 N) (an : A.Nonempty) (fits : 2*s<p)
    (budget : p^2*(A.card+((A ×ˢ Icc 1 N).filter
      (fun z => z.1+z.2∈A ∧ z.1+2*z.2∈A ∧ p∣z.2)).card)≤K*N*(Erdos142.r 3 s)^2) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ→Fin d→ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i,φ a i+φ (a+2*t) i=2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3*((B.image (fun x => ∑ i,(φ x i)^2)).card)^2*(B.card+E.card)
        ≤ K*N*B.card^3 := by
  classical
  let F := (A ×ˢ Icc 1 N).filter (fun z => z.1+z.2∈A ∧ z.1+2*z.2∈A ∧ p∣z.2)
  have pp : 0<p := by omega
  let : NeZero p := ⟨pp.ne'⟩
  obtain ⟨D,ds,free,card⟩ := exists_max_ap3_free s
  change p^2*(A.card+F.card)≤K*N*(Erdos142.r 3 s)^2 at budget
  rw [←card] at budget
  have dn : D.Nonempty := by
    apply card_pos.mp
    by_contra! zero
    have z := Nat.eq_zero_of_le_zero zero
    have ap := card_pos.mpr an
    have pos : 0 < p^2*(A.card+F.card) := by positivity
    rw [z] at budget
    simp only [zero_pow (by decide : 2≠0),Nat.mul_zero] at budget
    omega
  have no := fun a t ht ha hb hc => no_ap3_of_free free (u:=a) (t:=t) ht ha hb hc
  obtain ⟨size,ok⟩ := cyclic_seed_of_interval D ds no fits
  obtain ⟨B,ba,bn,E,cover,cheap⟩ := cyclic_chart_cost A aSub an _ (dn.image _) ok (by
    simpa only [size,F] using budget)
  obtain ⟨d,φ,inj,pairs,palette⟩ := unit_sphere_model E (ba.trans aSub) bn cover
  exact ⟨B,ba,bn,d,φ,E,inj,pairs,by simpa only [palette,one_pow,Nat.mul_one] using cheap⟩

end OMA.ModulusAveraging

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R3

open Finset

/-- No window at or above the square-root scale has sufficient interval seed density. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    (∀ Q : ℕ, 0<Q → Q≤N → N≤2*Q^2 → N*(Erdos142.r 3 (Q/2))^2 < (2*Q)^2*A.card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card)
        ≤ K * N * B.card ^ 3

/-- An eligible window exists, but every eligible window and every one of its primes has large exceptional progression mass. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    (∃ Q : ℕ, 0<Q ∧ Q≤N ∧ N≤2*Q^2 ∧ (2*Q)^2*A.card≤N*(Erdos142.r 3 (Q/2))^2) →
    (∀ Q : ℕ, 0<Q → Q≤N → N≤2*Q^2 → (2*Q)^2*A.card≤N*(Erdos142.r 3 (Q/2))^2 →
      let M := (Finset.Icc (Q+1) (2*Q)).filter Nat.Prime
      let T := (A ×ˢ Finset.Icc 1 N).filter (fun z => z.1+z.2∈A ∧ z.1+2*z.2∈A)
      N*(Erdos142.r 3 (Q/2))^2*M.card < (2*Q)^2*T.card ∧
      ∀ p∈M, N*(Erdos142.r 3 (Q/2))^2 < p^2*(T.filter (fun z => p∣z.2)).card) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card)
        ≤ K * N * B.card ^ 3

theorem necessary (h : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H1) : H1 ∧ H2 := by
  obtain ⟨K,bound⟩ := h
  refine ⟨⟨K,?_⟩,⟨K,?_⟩⟩
  · intro N A hN hA hf flat rich small density energy _
    exact bound N A hN hA hf flat rich small density energy
  · intro N A hN hA hf flat rich small density energy _ _
    exact bound N A hN hA hf flat rich small density energy

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.H1 := by
  classical
  rintro ⟨K₁,first⟩ ⟨K₂,second⟩
  let K := max 2 (max K₁ K₂)
  refine ⟨K,?_⟩
  intro N A hN hA hfree hflat htriple hsum hdense henergy
  let C := fun K : ℕ => ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card)
        ≤ K * N * B.card ^ 3
  have lift {k : ℕ} (small : k≤K) : C k → C K := by
    rintro ⟨B,ba,bn,d,f,E,inj,pairs,price⟩
    exact ⟨B,ba,bn,d,f,E,inj,pairs,price.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))⟩
  have aNon := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3.nonempty_of_ap3_gt hN htriple
  by_cases easy : C 2
  · exact lift (by dsimp [K]; omega) easy
  let good := fun Q : ℕ => 0<Q ∧ Q≤N ∧ N≤2*Q^2 ∧ (2*Q)^2*A.card≤N*(Erdos142.r 3 (Q/2))^2
  by_cases existsQ : ∃ Q, good Q
  · apply lift (k:=K₂) (by dsimp [K]; omega)
    apply second N A hN hA hfree hflat htriple hsum hdense henergy existsQ
    intro Q qpos _ scale density
    let M := (Icc (Q+1) (2*Q)).filter Nat.Prime
    let T := (A ×ˢ Icc 1 N).filter (fun z => z.1+z.2∈A ∧ z.1+2*z.2∈A)
    change N*(Erdos142.r 3 (Q/2))^2*M.card < (2*Q)^2*T.card ∧ _
    constructor
    · by_contra! low
      apply easy
      apply OMA.ModulusAveraging.prime_window_lattice_model (Q:=Q) (L:=1) (s:=Q/2) hA aNon qpos (by omega) scale
      change (2*Q)^2*(M.card*A.card+1*T.card) ≤ 2*N*(Erdos142.r 3 (Q/2))^2*M.card
      have pop := Nat.mul_le_mul_right M.card density
      nlinarith only [Nat.add_le_add pop low]
    · intro p hp
      by_contra! low
      have within := mem_Icc.mp (mem_filter.mp hp).1
      have smallPrice := (Nat.mul_le_mul_right A.card (Nat.pow_le_pow_left within.2 2)).trans density
      have eq : T.filter (fun z => p∣z.2) = (A ×ˢ Icc 1 N).filter
          (fun z => z.1+z.2∈A ∧ z.1+2*z.2∈A ∧ p∣z.2) := by
        ext z
        simp only [T,mem_filter,and_assoc]
      apply easy
      apply OMA.ModulusAveraging.interval_modulus_lattice_model (p:=p) (s:=Q/2) hA aNon (by omega)
      rw [←eq]
      nlinarith only [Nat.add_le_add smallPrice low]
  · apply lift (k:=K₁) (by dsimp [K]; omega)
    apply first N A hN hA hfree hflat htriple hsum hdense henergy
    intro Q qpos qN scale
    by_contra! density
    exact existsQ ⟨Q,qpos,qN,scale,density⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R3
