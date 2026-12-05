import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

/-!
# Reflection collisions and cyclic transference for the small-sumset case

Each ordered pair of elements contributes one unit to its reflection fiber. Jensen's
inequality on their populations pays the one-hot chart cost whenever the sumset size
squared times the second moment of the triple counts by step is at most N times
the population cubed. This includes every input with second moment at most |A|². Independently,
translating a cyclic progression-free pattern extracts a relatively large independent
subset. The first remaining step is a sparse ambient pattern bound of Behrend type.
The second is relative extraction for dense sets simultaneously failing both tests.

The relative independence formulation and indicator embedding occur in desk notes
#198895, #199419 and #199480. The present indicator lemma also allows exceptions. The reflection-fiber estimate below adds a
sufficient condition specific to small sumsets.
-/

open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1


private theorem indicator_chart {A B : Finset ℕ} {N K : ℕ}
    (hB : B ⊆ A) (hA : A ⊆ Icc 1 N) (hn : B.Nonempty)
    (E : Finset (ℕ × ℕ))
    (hE : ∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∈ B → (a,t) ∈ E)
    (hK : A.card^3 * (B.card+E.card) ≤ K*N*B.card^3) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ×ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0<t → a∈B → a+t∈B → a+2*t∈B →
        (¬∀ i, φ a i + φ (a+2*t) i = 2*φ (a+t) i) → (a,t)∈E) ∧
      A.card^3 * ((B.image (fun x => ∑ i, (φ x i)^2)).card)^2 * (B.card+E.card)
        ≤ K*N*B.card^3 := by
  classical
  let φ (x : ℕ) (i : Fin (N+1)) : ℤ := if i.val = x then 1 else 0
  have ix {x : ℕ} (hx : x ∈ B) : x < N+1 := by
    have := (mem_Icc.mp (hA (hB hx))).2
    omega
  refine ⟨B,hB,hn,N+1,φ,E,?_,fun a t ht ha hm he _ => hE a t ht ha hm he,?_⟩
  · intro x hx y hy h
    have eq := congrFun h (⟨x,ix hx⟩ : Fin (N+1))
    by_contra hne
    simp [φ,hne] at eq
  · have him : B.image (fun x => ∑ i, (φ x i)^2) = {1} := by
      have hval (x : ℕ) (hx : x ∈ B) : (∑ i, (φ x i)^2) = 1 := by
        let j : Fin (N+1) := ⟨x,ix hx⟩
        rw [Finset.sum_eq_single j]
        · simp [φ,j]
        · intro b _ hb
          have hh : b.val ≠ x := fun h => hb (Fin.ext h)
          simp [φ,hh]
        · simp
      ext z
      simp only [mem_image,mem_singleton]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact hval x hx
      · rintro rfl
        obtain ⟨x,hx⟩ := hn
        exact ⟨x,hx,hval x hx⟩
    rw [him]
    simpa using hK


/-- Cubic moment selection for reflection fibers with bounded total triple mass. -/
private theorem reflection_selection {ι : Type*} (S : Finset ι) (b e : ι → ℕ)
    {a N : ℕ} (hne : S.Nonempty) 
    (mass : ∑ i ∈ S, b i = a^2) (small : S.card^2 ≤ N*a)
    (budget : S.card^2 * (∑ i ∈ S, e i) ≤ N*a^3) :
    ∃ i ∈ S, a^3 * (b i + e i) ≤ 2*N*(b i)^3 := by
  classical
  have hj := pow_sum_le_card_mul_sum_pow (s := S) (f := b) (fun i _ => Nat.zero_le (b i)) 2
  change (∑ i ∈ S, b i)^3 ≤ S.card^2 * ∑ i ∈ S, (b i)^3 at hj
  rw [mass] at hj
  by_contra! h
  have hlt := sum_lt_sum_of_nonempty hne h
  rw [← mul_sum, ← mul_sum, sum_add_distrib, mass] at hlt
  have hpos : 0 < S.card := card_pos.mpr hne
  have hs := Nat.mul_lt_mul_of_pos_left hlt (pow_pos hpos 2)
  have hbase := Nat.mul_le_mul_right (a^2) small
  have hh := Nat.mul_le_mul_left (a^3) (Nat.add_le_add hbase budget)
  have hh' := Nat.mul_le_mul_left (2*N) hj
  nlinarith only [hh,hh',hs]

/-- Count the pairs `(a,g)` for which `f a + g` lies in the pattern, first by `a`
and then by the translate `g`. -/
theorem exists_translate_pullback {α G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Finset α) (D : Finset G) (f : α → G) :
    ∃ g : G, A.card * D.card ≤ Fintype.card G * (A.filter (fun a => f a + g ∈ D)).card := by
  classical
  let C (g : G) := A.filter (fun a => f a + g ∈ D)
  have hfiber (a : α) :
      ((univ : Finset G).filter (fun g => f a + g ∈ D)).card = D.card := by
    apply Finset.card_nbij' (fun g => f a + g) (fun d => -f a + d)
    · intro g hg
      exact (Finset.mem_filter.mp hg).2
    · intro d hd
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hd⟩
    · intro g _
      simp
    · intro d _
      simp
  have hsum : ∑ g : G, (C g).card = A.card * D.card := by
    calc
      _ = ∑ a ∈ A, ((univ : Finset G).filter (fun g => f a + g ∈ D)).card := by
        simp only [C, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
      _ = _ := by simp [hfiber]
  obtain ⟨g, _, hg⟩ :=
    Finset.exists_max_image (univ : Finset G) (fun g => (C g).card)
      ⟨0, Finset.mem_univ _⟩
  refine ⟨g, ?_⟩
  change A.card * D.card ≤ Fintype.card G * (C g).card
  calc
    _ = ∑ g' : G, (C g').card := hsum.symm
    _ ≤ ∑ _g' : G, (C g).card := Finset.sum_le_sum hg
    _ = _ := by simp [Nat.mul_comm]

/-- Pull back a translate of a cyclic 3-AP-free pattern to an interval in the naturals. -/
theorem exists_three_free_of_cyclic
    {N m : ℕ} [NeZero m] (hm : N < m) (A : Finset ℕ) (hA : A ⊆ Icc 1 N)
    (D : Finset (ZMod m)) (hD : ThreeAPFree (D : Set (ZMod m))) :
    ∃ B ⊆ A, (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card * D.card ≤ m * B.card := by
  classical
  obtain ⟨g, hg⟩ := exists_translate_pullback A D (fun a : ℕ => (a : ZMod m))
  let B := A.filter (fun a : ℕ => (a : ZMod m) + g ∈ D)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  refine ⟨B, hBA, ?_, ?_⟩
  · intro a t ht ha hb hc
    have haD := (Finset.mem_filter.mp ha).2
    have hbD := (Finset.mem_filter.mp hb).2
    have hcD := (Finset.mem_filter.mp hc).2
    have hmid :
        ((a : ZMod m) + g) + (((a+2*t : ℕ) : ZMod m) + g) =
          (((a+t : ℕ) : ZMod m) + g) + (((a+t : ℕ) : ZMod m) + g) := by
      push_cast
      ring
    have heq : (a : ZMod m) = ((a+t : ℕ) : ZMod m) :=
      add_right_cancel (hD haD hbD hcD hmid)
    have haN := (Finset.mem_Icc.mp (hA (hBA ha))).2
    have hbN := (Finset.mem_Icc.mp (hA (hBA hb))).2
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (haN.trans_lt hm),
      Nat.mod_eq_of_lt (hbN.trans_lt hm)] at heq
    omega
  · simpa only [B, ZMod.card] using hg

/-- The squared cyclic density bound transfers to a relative cubic bound. -/
theorem relative_cubic_of_cyclic_density {K N m : ℕ} [NeZero m] (hm : N < m)
    (A : Finset ℕ) (hA : A ⊆ Icc 1 N) (hAne : A.Nonempty)
    (D : Finset (ZMod m)) (hD : ThreeAPFree (D : Set (ZMod m)))
    (hdensity : A.card * m^2 ≤ K * N * D.card^2) :
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ K * N * B.card^2 := by
  obtain ⟨B, hBA, hfree, havg⟩ := exists_three_free_of_cyclic hm A hA D hD
  have hmpos : 0 < m := by omega
  have hcubic : A.card^3 ≤ K * N * B.card^2 := by
    refine Nat.le_of_mul_le_mul_left (c := m^2) ?_ (by positivity)
    calc
      _ = A.card^2 * (A.card * m^2) := by ring
      _ ≤ A.card^2 * (K * N * D.card^2) := Nat.mul_le_mul_left _ hdensity
      _ = K * N * (A.card * D.card)^2 := by ring
      _ ≤ K * N * (m * B.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left havg 2)
      _ = _ := by ring
  have hBne : B.Nonempty := by
    by_contra h
    have hBzero : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    have hApos := Finset.card_pos.mpr hAne
    simp [hBzero, Nat.ne_of_gt hApos] at hcubic
  exact ⟨B, hBA, hBne, hfree, hcubic⟩


theorem mem_starts {A : Finset ℕ} {a t : ℕ} :
    a ∈ (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)) ↔ a ∈ A ∧ a + t ∈ A ∧ a + 2 * t ∈ A :=
  mem_filter

/-- Reflection reverses the entries of the partner progression and preserves its step. -/
theorem mem_starts_reflection {A : Finset ℕ} {F : ℕ → Finset ℕ}
    (hF : ∀ s x, x ∈ F s ↔ x ∈ A ∧ ∃ y ∈ A, x + y = s) (s t a : ℕ) :
    a ∈ ((F s).filter (fun x => x+t ∈ (F s) ∧ x+2*t ∈ (F s))) ↔ a ∈ (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)) ∧ ∃ b ∈ (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)), a + b + 2 * t = s := by
  constructor
  · intro ha
    obtain ⟨ha₀, ha₁, ha₂⟩ := mem_starts.mp ha
    obtain ⟨ha₀A, b₂, hb₂, hs₂⟩ := (hF _ _).mp ha₀
    obtain ⟨ha₁A, b₁, hb₁, hs₁⟩ := (hF _ _).mp ha₁
    obtain ⟨ha₂A, b, hb, hs₀⟩ := (hF _ _).mp ha₂
    have h₁ : b + t = b₁ := by omega
    have h₂ : b + 2 * t = b₂ := by omega
    exact ⟨mem_starts.mpr ⟨ha₀A, ha₁A, ha₂A⟩,
      b, mem_starts.mpr ⟨hb, h₁ ▸ hb₁, h₂ ▸ hb₂⟩, by omega⟩
  · rintro ⟨ha, b, hb, hs⟩
    obtain ⟨ha₀, ha₁, ha₂⟩ := mem_starts.mp ha
    obtain ⟨hb₀, hb₁, hb₂⟩ := mem_starts.mp hb
    exact mem_starts.mpr ⟨(hF _ _).mpr ⟨ha₀, b + 2 * t, hb₂, by omega⟩,
      (hF _ _).mpr ⟨ha₁, b + t, hb₁, by omega⟩,
      (hF _ _).mpr ⟨ha₂, b, hb₀, by omega⟩⟩

private theorem card_starts_reflection_eq_card_filter {A : Finset ℕ} {F : ℕ → Finset ℕ}
    (hF : ∀ s x, x ∈ F s ↔ x ∈ A ∧ ∃ y ∈ A, x + y = s) (s t : ℕ) :
    (((F s).filter (fun x => x+t ∈ (F s) ∧ x+2*t ∈ (F s)))).card =
      (((A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)) ×ˢ (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A))).filter (fun p => p.1 + p.2 + 2 * t = s)).card := by
  apply card_bij (fun a _ => (a, s - (a + 2 * t)))
  · intro a ha
    obtain ⟨haA, b, hbA, hsum⟩ := (mem_starts_reflection hF s t a).mp ha
    have hb : s - (a + 2 * t) = b := by omega
    rw [hb]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨haA, hbA⟩, hsum⟩
  · intro a _ b _ hab
    exact congrArg Prod.fst hab
  · rintro ⟨a, b⟩ hab
    obtain ⟨habA, hsum⟩ := mem_filter.mp hab
    obtain ⟨haA, hbA⟩ := mem_product.mp habA
    have hb : s - (a + 2 * t) = b := by change a + b + 2 * t = s at hsum; omega
    exact ⟨a, (mem_starts_reflection hF s t a).mpr ⟨haA, b, hbA, hsum⟩, by rw [hb]⟩

/-- For a fixed step, progression counts in the fibers enumerate ordered pairs of starts. -/
theorem sum_card_starts_reflection {A S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hS : S = (A ×ˢ A).image (fun p => p.1 + p.2))
    (hF : ∀ s x, x ∈ F s ↔ x ∈ A ∧ ∃ y ∈ A, x + y = s) (t : ℕ) :
    ∑ s ∈ S, (((F s).filter (fun x => x+t ∈ (F s) ∧ x+2*t ∈ (F s)))).card = ((A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A))).card ^ 2 := by
  have hmap : (↑((A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)) ×ˢ (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A))) : Set (ℕ × ℕ)).MapsTo
      (fun p => p.1 + p.2 + 2 * t) (↑S : Set ℕ) := by
    rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp (mem_coe.mp hab)
    obtain ⟨_, _, ha₂⟩ := mem_starts.mp ha
    have hb₀ := (mem_starts.mp hb).1
    apply mem_coe.mpr
    rw [hS]
    exact mem_image.mpr ⟨(a + 2 * t, b), mem_product.mpr ⟨ha₂, hb₀⟩, by simp; omega⟩
  simp_rw [card_starts_reflection_eq_card_filter hF]
  rw [← card_eq_sum_card_fiberwise hmap, card_product, pow_two]

/-- Count the same progressions either as `(start, step)` pairs or grouped by step. -/
theorem card_progression_pairs (A D : Finset ℕ) :
    ((A ×ˢ D).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card =
      ∑ t ∈ D, ((A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A))).card := by
  let P := (A ×ˢ D).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  have hmap : (↑P : Set (ℕ × ℕ)).MapsTo Prod.snd (↑D : Set ℕ) := by
    intro p hp
    exact mem_coe.mpr (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2
  change P.card = _
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro t ht
  apply card_bij (fun p _ => p.1)
  · intro p hp
    obtain ⟨hpP, rfl⟩ := mem_filter.mp hp
    obtain ⟨hpAD, hp₁, hp₂⟩ := mem_filter.mp hpP
    exact mem_starts.mpr ⟨(mem_product.mp hpAD).1, hp₁, hp₂⟩
  · intro p hp q hq heq
    exact Prod.ext heq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · intro a ha
    obtain ⟨ha₀, ha₁, ha₂⟩ := mem_starts.mp ha
    exact ⟨(a, t), mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha₀, ht⟩, ha₁, ha₂⟩, rfl⟩, rfl⟩

/-- The total exception count in the reflection fibers is the second moment by step. -/
theorem sum_card_progression_pairs_reflection {A S : Finset ℕ} {F : ℕ → Finset ℕ}
    (hS : S = (A ×ˢ A).image (fun p => p.1 + p.2))
    (hF : ∀ s x, x ∈ F s ↔ x ∈ A ∧ ∃ y ∈ A, x + y = s) (D : Finset ℕ) :
    ∑ s ∈ S, (((F s) ×ˢ D).filter
      (fun p => p.1 + p.2 ∈ F s ∧ p.1 + 2 * p.2 ∈ F s)).card =
      ∑ t ∈ D, ((A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A))).card ^ 2 := by
  simp_rw [card_progression_pairs]
  rw [sum_comm]
  exact sum_congr rfl (fun t _ => sum_card_starts_reflection hS hF t)


def H1 : Prop :=
  ∃ K : ℕ, ∀ N a : ℕ, 0 < N → a^4 ≤ N^3 →
    ∃ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) ∧
      a*(2*N+1)^2 ≤ K*N*D.card^2

def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    let S := (A ×ˢ A).image (fun p => p.1+p.2)
    S.card^2 ≤ N*A.card → N^3 < A.card^4 →
    (∀ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) →
      N*D.card^2 < A.card*(2*N+1)^2) →
    N*A.card^3 < S.card^2 * (∑ t ∈ Icc 1 N, (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)).card^2) →
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ L*N*B.card^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  classical
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  let U := K+L+2
  refine ⟨U,?_⟩
  intro N A hN hA hfree hflat hrich hsmall
  obtain ⟨p,hp⟩ := card_pos.mp (hN.trans hrich)
  have ha : p.1 ∈ A := (mem_product.mp (mem_filter.mp hp).1).1
  have hne : A.Nonempty := ⟨_,ha⟩
  let S := (A ×ˢ A).image (fun p => p.1+p.2)
  let F := fun s : ℕ => A.filter (fun x => x ≤ s ∧ s-x ∈ A)
  let E := fun s => ((F s) ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ F s ∧ p.1+2*p.2 ∈ F s)
  have hS : S.Nonempty := ⟨_, mem_image.mpr ⟨(p.1,p.1),mem_product.mpr ⟨ha,ha⟩,rfl⟩⟩
  have hF (s : ℕ) (hs : s ∈ S) : (F s).Nonempty := by
    obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    exact ⟨x,mem_filter.mpr ⟨hx,by simp,by simpa using hy⟩⟩
  have hsum : (∑ s ∈ S, (E s).card) =
      ∑ t ∈ Icc 1 N, (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)).card^2 := by
    apply sum_card_progression_pairs_reflection (A := A) (F := F) rfl
    intro s x
    constructor
    · intro hx
      obtain ⟨hx,hle,hy⟩ := mem_filter.mp hx
      exact ⟨hx,s-x,hy,by omega⟩
    · rintro ⟨hx,y,hy,rfl⟩
      exact mem_filter.mpr ⟨hx,by omega,by simpa using hy⟩
  by_cases hm : S.card^2 * (∑ s ∈ S, (E s).card) ≤ N*A.card^3
  · have hmass : ∑ s ∈ S, (F s).card = A.card^2 := by
      have eq (s : ℕ) : (F s).card = ((A ×ˢ A).filter (fun p => p.1+p.2=s)).card := by
        apply card_bij (fun x _ => (x,s-x))
        · intro x hx
          obtain ⟨hx,hle,hy⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,by omega⟩
        · intro x _ y _ h
          exact congrArg Prod.fst h
        · rintro ⟨x,y⟩ hz
          obtain ⟨hz,hs⟩ := mem_filter.mp hz
          obtain ⟨hx,hy⟩ := mem_product.mp hz
          change x+y=s at hs
          have hsub : s-x=y := by omega
          exact ⟨x,mem_filter.mpr ⟨hx,by omega,hsub.symm ▸ hy⟩,by rw [hsub]⟩
      simp_rw [eq]
      dsimp [S]
      rw [← card_eq_sum_card_image,card_product,pow_two]
    obtain ⟨s,hs,hcost⟩ := reflection_selection S (fun s => (F s).card) (fun s => (E s).card)
      hS hmass hsmall hm
    apply indicator_chart (B := F s) (filter_subset _ _) hA (hF s hs) (E s)
    · intro a t ht ha hb hc
      have hend := (mem_Icc.mp (hA ((filter_subset _ _) hc))).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by omega⟩⟩,hb,hc⟩
    · exact hcost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (by dsimp [U]; omega)))
  have finish (B : Finset ℕ) (hB : B ⊆ A) (hn : B.Nonempty)
      (hf : ∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B)
      (hc : A.card^3 ≤ U*N*B.card^2) := indicator_chart hB hA hn ∅
        (fun a t ht ha hb he => (hf a t ht ha hb he).elim)
        (by simpa [pow_succ,Nat.mul_assoc] using Nat.mul_le_mul_right B.card hc)
  by_cases hd : ∃ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) ∧
      A.card*(2*N+1)^2 ≤ U*N*D.card^2
  · obtain ⟨D,hD,hbound⟩ := hd
    obtain ⟨B,hB,hn,hf,hc⟩ := relative_cubic_of_cyclic_density
      (by omega : N < 2*N+1) A hA hne D hD hbound
    exact finish B hB hn hf hc
  have mono (k d : ℕ) (hk : k ≤ U) : k*N*d^2 ≤ U*N*d^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)
  have dense : N^3 < A.card^4 := by
    by_contra! h
    obtain ⟨D,hD,hbound⟩ := hK N A.card hN h
    exact hd ⟨D,hD,hbound.trans (mono K D.card (by dsimp [U]; omega))⟩
  obtain ⟨B,hB,hn,hf,hc⟩ := hL N A hN hA hfree hflat hrich hsmall dense (by
    intro D hD
    by_contra! h
    exact hd ⟨D,hD,h.trans (by simpa using mono 1 D.card (by dsimp [U]; omega))⟩) (by rw [← hsum]; exact lt_of_not_ge hm)
  exact finish B hB hn hf (hc.trans (mono L B.card (by dsimp [U]; omega)))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1
