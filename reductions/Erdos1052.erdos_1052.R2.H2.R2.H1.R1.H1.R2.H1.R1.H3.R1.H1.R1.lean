import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1
import Mathlib

/-! Quantitative gaps in a rational product of disjoint dyadic prime rays.
The retained reciprocal product has numerator dividing a fixed multiple of the
product of the last primes. Each omitted tail loses at most 2/(q+1) at its
first omitted prime q. Integer separation gives a bound for some next prime
at every vector of prefix lengths, and hence a polynomial gap bound.
The two cases distinguish supports with quadratic gaps from those requiring
at least three rays and admitting arbitrarily large quadratic gaps.
The limiting-support setup comes from @manolosake and @strantalis. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1
open Finset Filter Topology Classical


/-- A finite disjoint union of growing dyadic rays with rational Euler product
has an explicitly bounded next prime at every cut. Its sorted elements have
eventually polynomial gaps of degree at most the number of rays. -/
theorem ray_gaps : ∀ {I D : Finset ℕ} {Q e : ℕ → ℕ → ℕ} {L : Set ℕ} {u v : ℕ},
    0 < u → 0 < v → I.Nonempty → (∀ q ∈ D, 0 < q) →
    L = (D : Set ℕ) ∪ {x | ∃ i ∈ I, x ∈ Set.range (Q i)} →
    (∀ i ∈ I, ∀ j, Q i j ∉ D) →
    (∀ i ∈ I, ∀ l ∈ I, i ≠ l → Disjoint (Set.range (Q i)) (Set.range (Q l))) →
    (∀ i ∈ I, StrictMono (Q i)) → (∀ i ∈ I, ∀ j, 0 < Q i j) →
    (∀ i ∈ I, ∀ j, 0 < e i j ∧ Q i (j+1)+1 = 2^(e i j)*Q i j) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
      atTop (𝓝 ((u:ℝ)/v)) →
    (∀ k : ℕ → ℕ, ∃ i ∈ I, Q i (k i+1)+1 ≤ 2*u*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j))) ∧ (∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^I.card) := by
  classical
  let stay (q : ℕ) : ℝ := (q:ℝ) / ((q:ℝ)+1)
  let invProd (D : Finset ℕ) : ℝ := ∏ q ∈ D, stay q
  let rayPrefix (q : ℕ → ℕ) (n : ℕ) : ℝ :=
    ∏ j ∈ Finset.range (n+1), stay (q j)

  have stay_pos {q : ℕ} (hq : 0 < q) : 0 < stay q := by unfold stay; positivity
  have stay_le_one (q : ℕ) : stay q ≤ 1 := by
    unfold stay
    apply (div_le_one (by positivity)).mpr
    linarith
  have stay_nonneg (q : ℕ) : 0 ≤ stay q := by unfold stay; positivity

  /- The first missing term bounds the entire reciprocal tail. -/
  have tail_bound (q : ℕ → ℕ) (h : ∀ j, 2*q j ≤ q (j+1)+1) (k m : ℕ)
      (hk : 1 ≤ q k) :
      ((q k:ℝ)-1)/((q k:ℝ)+1) ≤ ∏ j ∈ Finset.range m, stay (q (k+j)) := by
    induction m generalizing k with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      apply (div_le_one (by positivity)).mpr
      linarith
    | succ m ih =>
      rw [Finset.prod_range_succ']
      simp only [Nat.add_zero]
      have hg := h k
      have hh := ih (k+1) (by omega)
      simp only [Nat.add_assoc, Nat.add_comm 1] at hh
      have gg : (2:ℝ)*q k ≤ (q (k+1):ℝ)+1 := by exact_mod_cast hg
      calc
        _ ≤ (((q (k+1):ℝ)-1)/((q (k+1):ℝ)+1)) * stay (q k) := by
          unfold stay
          field_simp
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hh (stay_nonneg _)

  /- Exact integer numerator after all intermediate primes cancel. -/
  have prefix_cancel (q e : ℕ → ℕ) (hp : ∀ j, 0 < q j)
      (hs : ∀ j, q (j+1)+1 = 2^(e j)*q j) (n : ℕ) :
      ∃ A : ℕ, 0 < A ∧ rayPrefix q n = (q n:ℝ)/A := by
    induction n with
    | zero => exact ⟨q 0+1, by omega, by simp [rayPrefix,stay]⟩
    | succ n ih =>
      obtain ⟨a,ha,hv⟩ := ih
      refine ⟨a*2^(e n), by positivity, ?_⟩
      have st : (q (n+1):ℝ)+1 = 2^(e n)*(q n:ℝ) := by exact_mod_cast hs n
      have hq : (q n:ℝ) ≠ 0 := by exact_mod_cast (hp n).ne'
      have aa : (a:ℝ) ≠ 0 := by exact_mod_cast ha.ne'
      change (∏ j ∈ Finset.range ((n+1)+1), stay (q j)) = _
      rw [Finset.prod_range_succ]
      change rayPrefix q n * stay (q (n+1)) = _
      rw [hv]
      unfold stay
      push_cast
      rw [st]
      field_simp


  let members (q : ℕ → ℕ) (k : ℕ) := (Finset.range (k+1)).image q
  let box (I D : Finset ℕ) (Q : ℕ → ℕ → ℕ) (k : ℕ → ℕ) :=
    D ∪ I.biUnion (fun i => members (Q i) (k i))

  have invProd_anti {A B : Finset ℕ} (h : A ⊆ B) : invProd B ≤ invProd A :=
    Finset.prod_le_prod_of_subset_of_le_one h (fun _ _ => stay_nonneg _) (fun _ _ _ => stay_le_one _)

  have box_prod {I D : Finset ℕ} {Q : ℕ → ℕ → ℕ} (k : ℕ → ℕ)
      (hn : ∀ i ∈ I, ∀ j, Q i j ∉ D)
      (hd : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → Disjoint (Set.range (Q i)) (Set.range (Q l)))
      (hi : ∀ i ∈ I, Function.Injective (Q i)) :
      invProd (box I D Q k) = invProd D * ∏ i ∈ I, rayPrefix (Q i) (k i) := by
    classical
    have dis : Disjoint D (I.biUnion (fun i => members (Q i) (k i))) := by
      apply Finset.disjoint_left.mpr
      intro x hx hm
      obtain ⟨i,hi,j,hj,rfl⟩ := by simpa [members] using hm
      exact hn i hi j hx
    have pair : Set.PairwiseDisjoint (I : Set ℕ) (fun i => members (Q i) (k i)) := by
      intro i ii l ll ne
      apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨m,_,eq⟩ := Finset.mem_image.mp hy
      exact Set.disjoint_left.mp (hd i ii l ll ne) ⟨j,rfl⟩ ⟨m,eq⟩
    unfold invProd box
    rw [Finset.prod_union dis,Finset.prod_biUnion pair]
    congr 1
    apply Finset.prod_congr rfl
    intro i ii
    unfold members rayPrefix
    rw [Finset.prod_image (fun _ _ _ _ eq => hi i ii eq)]

  have box_fraction {I D : Finset ℕ} {Q e : ℕ → ℕ → ℕ} (k : ℕ → ℕ)
      (hn : ∀ i ∈ I, ∀ j, Q i j ∉ D)
      (hd : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → Disjoint (Set.range (Q i)) (Set.range (Q l)))
      (hi : ∀ i ∈ I, Function.Injective (Q i))
      (hp : ∀ i ∈ I, ∀ j, 0 < Q i j)
      (hs : ∀ i ∈ I, ∀ j, Q i (j+1)+1 = 2^(e i j)*Q i j) :
      ∃ A : ℕ, 0 < A ∧ invProd (box I D Q k) =
        (((∏ q ∈ D,q) * ∏ i ∈ I,Q i (k i) : ℕ):ℝ)/A := by
    classical
    choose a apos av using fun i (ii : i ∈ I) => prefix_cancel (Q i) (e i) (hp i ii) (hs i ii) (k i)
    let den (i : ℕ) := if ii : i ∈ I then a i ii else 1
    refine ⟨(∏ q ∈ D,(q+1)) * ∏ i ∈ I,den i, Nat.mul_pos (Finset.prod_pos (fun _ _ => by omega))
      (Finset.prod_pos (fun i ii => by simpa [den,ii] using apos i ii)), ?_⟩
    rw [box_prod k hn hd hi]
    have h : ∀ i ∈ I, rayPrefix (Q i) (k i) = (Q i (k i):ℝ)/(den i:ℝ) := by
      intro i ii
      simpa [den,ii] using av i ii
    simp only [invProd,stay,Finset.prod_congr rfl h,Finset.prod_div_distrib]
    push_cast
    ring

  /- Any product of reciprocal survivals loses at most the sum of their losses. -/
  have union_bound (I : Finset ℕ) (f : ℕ → ℝ) {d : ℝ} (h : ∀ i ∈ I, 0 ≤ f i ∧
      f i ≤ 1 ∧ 1-d ≤ f i) : 1-I.card*d ≤ ∏ i ∈ I, f i := by
    classical
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      have hh := h i (by simp)
      have hs := ih (fun j jj => h j (Finset.mem_insert_of_mem jj))
      have hu : ∏ j ∈ s,f j ≤ 1 := Finset.prod_le_one
        (fun j jj => (h j (Finset.mem_insert_of_mem jj)).1)
        (fun j jj => (h j (Finset.mem_insert_of_mem jj)).2.1)
      rw [Finset.card_insert_of_notMem his,Finset.prod_insert his,Nat.cast_add,Nat.cast_one]
      nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hh.2.1) (sub_nonneg.mpr hu),hh.2.2]



  have box_survival {I D : Finset ℕ} {Q : ℕ → ℕ → ℕ} (k : ℕ → ℕ) (m M : ℕ)
      (hn : ∀ i ∈ I, ∀ j, Q i j ∉ D)
      (hd : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → Disjoint (Set.range (Q i)) (Set.range (Q l)))
      (hi : ∀ i ∈ I, Function.Injective (Q i))
      (hp : ∀ i ∈ I, ∀ j, 0 < Q i j)
      (hg : ∀ i ∈ I, ∀ j, 2*Q i j ≤ Q i (j+1)+1)
      (hm : ∀ i ∈ I, M ≤ Q i (k i+1)) :
      invProd (box I D Q k) * (1-I.card*(2/((M:ℝ)+1))) ≤
        invProd (box I D Q (fun i => k i+m)) := by
    classical
    let f i := ∏ j ∈ Finset.range m, stay (Q i (k i+1+j))
    have h (i) (ii : i ∈ I) : 0 ≤ f i ∧ f i ≤ 1 ∧ 1-2/((M:ℝ)+1) ≤ f i := by
      refine ⟨Finset.prod_nonneg fun _ _ => stay_nonneg _, Finset.prod_le_one
        (fun _ _ => stay_nonneg _) (fun _ _ => stay_le_one _),?_⟩
      apply le_trans _ (tail_bound (Q i) (hg i ii) (k i+1) m (hp i ii _))
      have hmq : (M:ℝ) ≤ Q i (k i+1) := by exact_mod_cast hm i ii
      field_simp
      linarith
    have heq (i : ℕ) : rayPrefix (Q i) (k i+m) = rayPrefix (Q i) (k i) * f i := by
      unfold rayPrefix f
      rw [show k i+m+1 = (k i+1)+m by omega,Finset.prod_range_add]
    rw [box_prod (fun i => k i+m) hn hd hi, Finset.prod_congr rfl (fun i (_ : i ∈ I) => heq i),
      Finset.prod_mul_distrib, ← mul_assoc, ← box_prod _ hn hd hi]
    exact mul_le_mul_of_nonneg_left (union_bound I f h) (Finset.prod_nonneg fun _ _ => stay_nonneg _)

  let cutoff (L : Set ℕ) (K : ℕ) : Finset ℕ := by
    classical
    exact (Finset.range (2^K)).filter (· ∈ L)

  have cutoff_event {L : Set ℕ} {x : ℕ} (hx : x ∈ L) :
      ∀ᶠ K : ℕ in atTop, x ∈ cutoff L K := by
    classical
    filter_upwards [eventually_ge_atTop x] with K hK
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hK.trans_lt (Nat.lt_two_pow_self)),hx⟩

  have exhaust_boxes {I D : Finset ℕ} {Q : ℕ → ℕ → ℕ} {L : Set ℕ}
      (k : ℕ → ℕ) (hl : L = (D : Set ℕ) ∪ {x | ∃ i ∈ I, x ∈ Set.range (Q i)})
      {v : ℝ} (hv : Tendsto (fun K => invProd (cutoff L K)) atTop (𝓝 v)) :
      Tendsto (fun m => invProd (box I D Q (fun i => k i+m))) atTop (𝓝 v) := by
    classical
    have sub (m : ℕ) : (box I D Q (fun i => k i+m) : Set ℕ) ⊆ L := by
      intro x hx
      rw [hl]
      rcases Finset.mem_union.mp hx with hx|hx
      · exact Or.inl hx
      · obtain ⟨i,ii,hh⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hh
        exact Or.inr ⟨i,ii,j,eq⟩
    have cover (x : ℕ) (hx : x ∈ L) :
        ∀ᶠ m : ℕ in atTop, x ∈ box I D Q (fun i => k i+m) := by
      rw [hl] at hx
      rcases hx with hx|⟨i,ii,j,rfl⟩
      · exact Eventually.of_forall fun _ => Finset.mem_union_left _ hx
      · filter_upwards [eventually_ge_atTop j] with m hm
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,ii,
          Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by change j < k i+m+1; omega),rfl⟩⟩)
    apply tendsto_order.mpr
    constructor
    · intro x hx
      apply Eventually.of_forall
      intro m
      apply hx.trans_le
      apply le_of_tendsto hv
      have h := (eventually_all_finset (box I D Q (fun i => k i+m))).mpr
        (fun x hh => cutoff_event (sub m hh))
      filter_upwards [h] with K hh
      exact invProd_anti hh
    · intro x hx
      obtain ⟨K,hK⟩ := ((tendsto_order.mp hv).2 x hx).exists
      have h := (eventually_all_finset (cutoff L K)).mpr
        (fun x hh => cover x (Finset.mem_filter.mp hh).2)
      filter_upwards [h] with m hm
      exact (invProd_anti hm).trans_lt hK



  have box_mono {I D : Finset ℕ} {Q : ℕ → ℕ → ℕ} {k l : ℕ → ℕ}
      (h : ∀ i ∈ I, k i ≤ l i) : box I D Q k ⊆ box I D Q l := by
    apply Finset.union_subset_union_right
    apply Finset.biUnion_mono
    intro i ii
    apply Finset.image_subset_image
    exact Finset.range_mono (Nat.succ_le_succ (h i ii))

  /- Integer separation at a finite prefix, combined with the simultaneous tail bound. -/
  have no_joint_gap {I D : Finset ℕ} {Q e : ℕ → ℕ → ℕ} {L : Set ℕ} {u v : ℕ}
      (hu : 0 < u) (hne : I.Nonempty) (hD : ∀ q ∈ D, 0 < q)
      (hl : L = (D : Set ℕ) ∪ {x | ∃ i ∈ I, x ∈ Set.range (Q i)})
      (hn : ∀ i ∈ I, ∀ j, Q i j ∉ D)
      (hd : ∀ i ∈ I, ∀ l ∈ I, i ≠ l → Disjoint (Set.range (Q i)) (Set.range (Q l)))
      (hi : ∀ i ∈ I, Function.Injective (Q i))
      (hp : ∀ i ∈ I, ∀ j, 0 < Q i j)
      (he : ∀ i ∈ I, ∀ j, 0 < e i j)
      (hs : ∀ i ∈ I, ∀ j, Q i (j+1)+1 = 2^(e i j)*Q i j)
      (hc : Tendsto (fun K => invProd (cutoff L K)) atTop (𝓝 ((v:ℝ)/u)))
      (k : ℕ → ℕ) :
      ∃ i ∈ I, Q i (k i+1)+1 ≤ 2*u*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j)) := by
    classical
    let B := (∏ q ∈ D,q)*∏ i ∈ I,Q i (k i)
    let M := 2*u*I.card*B
    by_contra! bad
    have hm : ∀ i ∈ I, M ≤ Q i (k i+1) := by
      intro i ii
      have h := bad i ii
      change M < Q i (k i+1)+1 at h
      omega
    have hg (i) (ii : i ∈ I) (j) : 2*Q i j ≤ Q i (j+1)+1 := by
      rw [hs i ii j]
      exact Nat.mul_le_mul_right _ ((by decide : 2^1 ≤ 2).trans
        (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) (he i ii j))))
    have lim := exhaust_boxes k hl hc
    have low := le_of_tendsto_of_tendsto' tendsto_const_nhds lim
      (fun m => box_survival k m M hn hd hi hp hg hm)
    have upper : (v:ℝ)/u ≤ invProd (box I D Q (fun i => k i+1)) := by
      apply le_of_tendsto lim
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact invProd_anti (box_mono (fun i _ => Nat.add_le_add_left hm (k i)))
    have ppos (i) (ii : i ∈ I) (n) : 0 < rayPrefix (Q i) n :=
      Finset.prod_pos fun j _ => stay_pos (hp i ii j)
    have strict : invProd (box I D Q (fun i => k i+1)) < invProd (box I D Q k) := by
      rw [box_prod _ hn hd hi,box_prod k hn hd hi]
      apply mul_lt_mul_of_pos_left _ (Finset.prod_pos fun q qq => stay_pos (hD q qq))
      apply Finset.prod_lt_prod_of_nonempty (fun i ii => ppos i ii _) _ hne
      intro i ii
      change (∏ j ∈ Finset.range ((k i+1)+1),stay (Q i j)) < _
      rw [Finset.prod_range_succ]
      apply mul_lt_of_lt_one_right (ppos i ii _)
      unfold stay
      exact (div_lt_one (by positivity)).mpr (by linarith)
    obtain ⟨A,hA,hval⟩ := box_fraction (e := e) k hn hd hi hp hs
    change invProd (box I D Q k) = (B:ℝ)/A at hval
    rw [hval] at low
    have sep := upper.trans_lt strict
    rw [hval] at sep
    have hA' : (0:ℝ)<A := by exact_mod_cast hA
    have hu' : (0:ℝ)<u := by exact_mod_cast hu
    have hn : v*A < B*u := by exact_mod_cast (div_lt_div_iff₀ hu' hA').mp sep
    have one : (v:ℝ)*A+1 ≤ B*u := by exact_mod_cast Nat.succ_le_of_lt hn
    have hden : (0:ℝ) < (M:ℝ)+1 := by positivity
    have eqM : (M:ℝ) = 2*u*I.card*B := by simp [M]
    field_simp at low
    nlinarith only [low,mul_le_mul_of_nonneg_right one hden.le,eqM]


  let Budget (u : ℕ) (I D : Finset ℕ) (Q : ℕ → ℕ → ℕ) : Prop :=
    ∀ k : ℕ → ℕ, ∃ i ∈ I, Q i (k i+1)+1 ≤
      2*u*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j))

  let Growth (L : Set ℕ) (d : ℕ) : Prop :=
    ∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^d

  have polynomial_growth {I D : Finset ℕ} {Q : ℕ → ℕ → ℕ} {L : Set ℕ} {u : ℕ}
      (hl : L = (D : Set ℕ) ∪ {x | ∃ i ∈ I, x ∈ Set.range (Q i)})
      (hmono : ∀ i ∈ I, StrictMono (Q i))
      (budget : Budget u I D Q) : Growth L I.card := by
    classical
    refine ⟨2*u*I.card*(∏ q ∈ D,q),I.sup (fun i => Q i 0),?_⟩
    intro t ht
    have crossing (i : ℕ) (ii : i ∈ I) : ∃ k, Q i k ≤ t ∧ t < Q i (k+1) := by
      have witness : ∃ n, t < Q i n := ⟨t+1,(Nat.lt_succ_self _).trans_le ((hmono i ii).id_le _)⟩
      have h0 : Q i 0 ≤ t := (Finset.le_sup (f := fun i => Q i 0) ii).trans ht
      have hpos : 0 < Nat.find witness := by
        by_contra! hn
        have := Nat.find_spec witness
        simp [Nat.eq_zero_of_le_zero hn] at this
        omega
      have heq : Nat.find witness - 1 + 1 = Nat.find witness := by omega
      refine ⟨Nat.find witness-1, Nat.le_of_not_gt (Nat.find_min witness (by omega)),?_⟩
      rw [heq]
      exact Nat.find_spec witness
    choose idx prev nxt using crossing
    let k i := if ii : i ∈ I then idx i ii else 0
    obtain ⟨i,ii,h⟩ := budget k
    refine ⟨Q i (k i+1),?_,by simpa [k,ii] using nxt i ii,?_⟩
    · rw [hl]
      exact Or.inr ⟨i,ii,_,rfl⟩
    · have hprod : ∏ j ∈ I,Q j (k j) ≤ t^I.card := by
        calc
          _ ≤ ∏ _j ∈ I,t := Finset.prod_le_prod' (fun j jj => by simpa [k,jj] using prev j jj)
          _ = _ := by simp
      calc
        _ ≤ 2*u*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j)) := (Nat.le_succ _).trans h
        _ ≤ _ := by simpa only [mul_assoc] using Nat.mul_le_mul_left (2*u*I.card) (Nat.mul_le_mul_left (∏ q ∈ D,q) hprod)



  intro I D Q e L u v hu hv ne dp hl hn hd mono qp st hlim
  have hc : Tendsto (fun K => invProd (cutoff L K)) atTop (𝓝 ((v:ℝ)/u)) := by
    have hz : (u:ℝ)/(v:ℝ) ≠ 0 := by positivity
    convert hlim.inv₀ hz using 1
    · ext K
      simp [invProd,cutoff,stay,inv_div]
    · simp [inv_div]
  have hb : Budget u I D Q := no_joint_gap hu ne dp hl hn hd (fun i ii => (mono i ii).injective)
    qp (fun i ii j => (st i ii j).1) (fun i ii j => (st i ii j).2) hc
  exact ⟨hb,polynomial_growth hl mono hb⟩

/-- The limiting support has quadratic gaps and a next-prime budget at every cut. -/
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        (∀ k : ℕ → ℕ, ∃ i ∈ I, Q i (k i+1)+1 ≤ 4*c*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j))) ∧ (∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^I.card) ∧ (∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^2)) →
    (∀ K : ℕ, ∀ᶠ n in atTop, ∃ q ∈ S n, K < q ∧ q ≠ p n ∧ q ≠ r n ∧ q.Prime ∧ q ∣ 2^(a n)+1) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

/-- Arbitrarily large quadratic gaps require at least three rays with a polynomial gap bound. -/
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n) ∧
        (∀ k : ℕ → ℕ, ∃ i ∈ I, Q i (k i+1)+1 ≤ 4*c*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j))) ∧ (∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^I.card) ∧ 3 ≤ I.card ∧ ¬ (∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^2)) →
    (∀ K : ℕ, ∀ᶠ n in atTop, ∃ q ∈ S n, K < q ∧ q ≠ p n ∧ q ≠ r n ∧ q.Prime ∧ q ∣ 2^(a n)+1) → ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1.H1 := by
  classical
  intro h1 h2 c a S p r L co ex data stable limit deficit rays third
  obtain ⟨I,D,Q,e,card,hl,hn,hd,steps⟩ := rays
  have positive (q) (hh : q ∈ L) : 3 ≤ q := by
    obtain ⟨n,h⟩ := (stable q).exists
    exact (Finset.mem_Icc.mp ((data n).2.2.1 (h.mpr hh))).1
  have dpos (q) (hh : q ∈ D) : 0 < q := by
    have := positive q (hl.symm ▸ Or.inl hh)
    omega
  have qp (i) (ii : i ∈ I) (j) : 3 ≤ Q i j :=
    positive _ (hl.symm ▸ Or.inr ⟨i,ii,j,rfl⟩)
  have mono (i) (ii : i ∈ I) : StrictMono (Q i) := by
    apply strictMono_nat_of_lt_succ
    intro j
    obtain ⟨ep,st⟩ := steps i ii j
    have hg : 2 ≤ 2^(e i j) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) ep)
    have := Nat.mul_le_mul_right (Q i j) hg
    have := qp i ii j
    omega
  let σ := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have sig : 0 < σ := Finset.prod_pos fun q _ => by omega
  have cpos := co.pos
  obtain ⟨bud,gr⟩ := ray_gaps (u := 2*c) (v := σ) (by omega) sig
    (Finset.card_pos.mp (by omega)) dpos hl hn hd mono
    (fun i ii j => by have := qp i ii j; omega) steps (by simpa [σ] using limit)
  have b4 : (∀ k : ℕ → ℕ, ∃ i ∈ I, Q i (k i+1)+1 ≤ 4*c*I.card*((∏ q ∈ D,q)*∏ j ∈ I,Q j (k j))) := by
    simpa only [show 2*(2*c)=4*c by omega] using bud
  by_cases quad : (∃ C T : ℕ, ∀ t ≥ T, ∃ q ∈ L, t < q ∧ q ≤ C*t^2)
  · exact h1 c a S p r L co ex data stable limit deficit
      ⟨I,D,Q,e,card,hl,hn,hd,steps,b4,gr,quad⟩ third
  · have many : 3 ≤ I.card := by
      by_contra! h
      have eq : I.card = 2 := by omega
      exact quad (eq ▸ gr)
    exact h2 c a S p r L co ex data stable limit deficit
      ⟨I,D,Q,e,card,hl,hn,hd,steps,b4,gr,many,quad⟩ third

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H1_R1
