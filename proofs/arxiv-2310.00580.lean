import OMAStatements.S_arxiv_2310_00580

open Finset OMA.S_arxiv_2310_00580

private lemma pile_add (u : Vertex) (m n : ℕ) :
    pile u (m+n) = pile u m + pile u n := by
  ext v
  by_cases h : v = u <;> simp [pile,h]

private lemma split_sum {M : Type*} [AddCommMonoid M] {A : Finset ℕ} {i : ℕ}
    (hi : i ∉ A) (g : Finset ℕ → M) :
    ∑ x ∈ (insert i A).powerset, g x =
      (∑ x ∈ A.powerset, g x) + ∑ x ∈ A.powerset, g (insert i x) := by
  rw [powerset_insert, sum_union]
  · congr 1
    apply sum_image
    intro x hx y hy h
    have hx' : i ∉ x := fun h => hi (mem_powerset.mp hx h)
    have hy' : i ∉ y := fun h => hi (mem_powerset.mp hy h)
    simpa [hx',hy'] using congrArg (fun s : Finset ℕ => s.erase i) h
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    exact hi (mem_powerset.mp hx (mem_insert_self _ _))

private lemma sumCan {D r : Finset ℕ} {ι : Type*} (s : Finset ι) (a b : ι → Config)
    (h : ∀ x ∈ s, Can D r (a x) (b x)) : Can D r (∑ x ∈ s, a x) (∑ x ∈ s, b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Can.keep (D := D) (r := r) (a := 0) le_rfl)
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun x hx => h x (mem_insert_of_mem hx))

private lemma manyMoves {D r : Finset ℕ} {u v : Vertex} (e : Edge D r u v) (k : ℕ) :
    Can D r (pile u (2*k)) (pile v k) := by
  induction k with
  | zero => have hp (x : Vertex) : pile x 0 = 0 := by ext; simp [pile]
            simp only [Nat.mul_zero, hp]
            exact Can.keep le_rfl
  | succ k ih =>
    rw [Nat.mul_succ, pile_add, pile_add]
    exact ih.add (Can.move e)

private def tot (A : Finset ℕ) (c : Finset ℕ → ℕ) := ∑ x ∈ A.powerset, c x
private def half (n : ℕ) := (n+1)/2

private def Down (D r A : Finset ℕ) (f : Finset ℕ → Vertex) :=
  ∀ (x : Finset ℕ), x ⊆ A → ∀ i ∈ A, i ∉ x → Edge D r (f (insert i x)) (f x)

private lemma lowerFace {D r A : Finset ℕ} {i : ℕ} {f}
    (H : Down D r (insert i A) f) : Down D r A f :=
  fun x hx j hj h => H x (hx.trans (subset_insert _ _)) j (mem_insert_of_mem hj) h

private lemma upperFace {D r A : Finset ℕ} {i : ℕ} {f} (hi : i ∉ A)
    (H : Down D r (insert i A) f) : Down D r A (fun x => f (insert i x)) := by
  intro x hx j hj hjx
  have hji : j ≠ i := fun e => hi (e ▸ hj)
  simpa only [insert_comm j i] using
    H (insert i x) (insert_subset_insert i hx) j (mem_insert_of_mem hj)
      (show j ∉ insert i x by simp [hji,hjx])

private lemma lateral {D r A : Finset ℕ} {i : ℕ} {f} (hi : i ∉ A)
    (H : Down D r (insert i A) f) (x : Finset ℕ) (hx : x ∈ A.powerset) :
    Edge D r (f (insert i x)) (f x) :=
  H x ((mem_powerset.mp hx).trans (subset_insert _ _)) i (mem_insert_self _ _)
    (fun h => hi (mem_powerset.mp hx h))

private lemma splitResource {D r : Finset ℕ} {u v : Vertex} (e : Edge D r v u)
    (a b t : ℕ) (ht : t ≤ b/2) :
    Can D r (pile u a + pile v b) (pile u (a+t) + pile v (b-2*t)) := by
  have h := (Can.keep (D := D) (r := r) (a := pile u a) le_rfl).add
    ((manyMoves e t).add (Can.keep (a := pile v (b-2*t)) le_rfl))
  rw [← pile_add, show 2*t+(b-2*t)=b by omega] at h
  simpa only [pile_add, add_assoc] using h

private lemma transfer {D r A : Finset ℕ} {i : ℕ} {f} (hi : i ∉ A)
    (H : Down D r (insert i A) f) (c t : Finset ℕ → ℕ)
    (ht : ∀ x ∈ A.powerset, t x ≤ c (insert i x)/2) :
    Can D r (face (insert i A) f c)
      (face A f (fun x => c x+t x) +
       face A (fun x => f (insert i x)) (fun x => c (insert i x)-2*t x)) := by
  unfold face
  rw [split_sum hi, ← sum_add_distrib, ← sum_add_distrib]
  exact sumCan _ _ _ fun x hx => splitResource (lateral hi H x hx) _ _ _ (ht x hx)

private lemma dropRight {D r} {a b a' : Config} (h : Can D r a a') :
    Can D r (a+b) a' := (Can.keep (show a ≤ a+b from le_self_add)).trans h

private lemma dropLeft {D r} {a b b' : Config} (h : Can D r b b') :
    Can D r (a+b) b' := (Can.keep (show b ≤ a+b from le_add_self)).trans h

private lemma take_some (s : Finset (Finset ℕ)) (b : Finset ℕ → ℕ) (k : ℕ)
    (hk : k ≤ ∑ x ∈ s, b x) :
    ∃ t : Finset ℕ → ℕ, (∀ x ∈ s, t x ≤ b x) ∧ ∑ x ∈ s, t x = k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => exact ⟨fun _ => 0, by simp, by simpa using (Nat.eq_zero_of_le_zero (by simpa using hk)).symm⟩
  | @insert a s ha ih =>
    rw [sum_insert ha] at hk
    obtain ⟨t, ht, he⟩ := ih (k-b a) (by omega)
    refine ⟨Function.update t a (min k (b a)), ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hx ha)] using ht x hx
    · rw [sum_insert ha, Function.update_self]
      have h : ∑ x ∈ s, Function.update t a (min k (b a)) x = ∑ x ∈ s, t x :=
        sum_congr rfl fun x hx => Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _
      rw [h,he]
      omega

private lemma tot_mono {A : Finset ℕ} {a b : Finset ℕ → ℕ}
    (h : ∀ x ∈ A.powerset, a x ≤ b x) : tot A a ≤ tot A b := sum_le_sum h

private lemma tot_add (A : Finset ℕ) (a b : Finset ℕ → ℕ) :
    tot A (fun x => a x + b x) = tot A a + tot A b := sum_add_distrib

private lemma tot_split {A : Finset ℕ} {i : ℕ} (hi : i ∉ A) (c : Finset ℕ → ℕ) :
    tot (insert i A) c = tot A c + tot A (fun x => c (insert i x)) := split_sum hi c

private lemma pile_le {v : Vertex} {a b : ℕ} (h : a ≤ b) : pile v a ≤ pile v b := by
  intro u
  by_cases e : u = v <;> simp [pile,e,h]

private lemma nat_halves (A : Finset ℕ) (c : Finset ℕ → ℕ) :
    tot A (fun x => c x / 2) + tot A (fun x => half (c x)) = tot A c := by
  rw [← tot_add]
  apply sum_congr rfl
  intro x _
  dsimp [half]
  omega

private lemma rounding (A : Finset ℕ) (c : Finset ℕ → ℕ) :
    tot A (fun x => half (c x)) ≤ tot A (fun x => c x / 2) + 2^A.card := by
  have h : tot A (fun x => half (c x)) ≤ tot A (fun x => c x/2+1) :=
    tot_mono fun x _ => by dsimp [half]; omega
  simpa [tot,sum_add_distrib] using h

private lemma chung {D r : Finset ℕ} (A : Finset ℕ) :
    ∀ f : Finset ℕ → Vertex, Down D r A f → ∀ c : Finset ℕ → ℕ,
      (2^A.card ≤ tot A c → Can D r (face A f c) (pile (f ∅) 1)) ∧
      (2^A.card < tot A (fun x => half (c x)) → Can D r (face A f c) (pile (f ∅) 2)) := by
  induction A using Finset.induction_on with
  | empty =>
    intro f H c
    simp [tot,face,half]
    constructor <;> intro h <;> apply Can.keep <;> apply pile_le <;> omega
  | @insert i A hi ih =>
    intro f H c
    let b := fun x : Finset ℕ => c (insert i x)
    let g := fun x : Finset ℕ => f (insert i x)
    let M := 2^A.card
    have hl := lowerFace H
    have hu : Down D r A g := upperFace hi H
    have edge : Edge D r (g ∅) (f ∅) := lateral hi H ∅ (by simp)
    have split : face (insert i A) f c = face A f c + face A g b := split_sum hi _
    have eh : tot A (fun x => half (c x)) ≤ tot A c := tot_mono fun x _ => by
      dsimp [half]; omega
    have j := nat_halves A b
    have rnd := rounding A b
    rw [card_insert_of_notMem hi, pow_succ, tot_split hi, tot_split hi]
    change (M*2 ≤ tot A c + tot A b → _) ∧
      (M*2 < tot A (fun x => half (c x)) + tot A (fun x => half (b x)) → _)
    constructor
    · intro ht
      by_cases hb : M < tot A (fun x => half (b x))
      · rw [split]
        exact dropLeft (((ih g hu b).2 hb).trans (Can.move edge))
      · have tr := transfer hi H c (fun x => b x / 2) (fun _ _ => le_rfl)
        apply tr.trans
        apply dropRight
        apply (ih f hl _).1
        rw [tot_add]
        change M ≤ _
        omega
    · intro ht
      by_cases hc : M < tot A (fun x => half (c x))
      · rw [split]
        exact dropRight ((ih f hl c).2 hc)
      · let k := M - tot A c
        have hk : k ≤ tot A (fun x => b x/2) := by
          change tot A (fun x => half (b x)) ≤ tot A (fun x => b x/2) + M at rnd
          dsimp [k]; omega
        obtain ⟨t,hb,hs⟩ := take_some A.powerset (fun x => b x/2) k hk
        change tot A t = k at hs
        have tr := transfer hi H c t hb
        let rem := fun x => b x - 2*t x
        have eqr : tot A (fun x => half (rem x)) + tot A t =
            tot A (fun x => half (b x)) := by
          rw [← tot_add]
          apply sum_congr rfl
          intro x hx
          have := hb x hx
          dsimp [rem,half]
          omega
        have h1 := (ih f hl (fun x => c x + t x)).1 (by
          rw [tot_add,hs]; change M ≤ tot A c + (M - tot A c); omega)
        have h2 := (ih g hu rem).2 (by change M < _; dsimp [k] at hs; omega)
        have h := h1.add (h2.trans (Can.move edge))
        rw [← pile_add] at h
        exact tr.trans h

private def contribution (i : ℕ) (x : Finset ℕ) (m : ℕ) : ℚ :=
  if i ∈ x then ((m/2 : ℕ) : ℚ) / x.card else (m : ℚ)/(x.card+1)

private lemma compressed_sum {A : Finset ℕ} {i : ℕ} (hi : i ∈ A)
    (c : Finset ℕ → ℕ) :
    weight (A.erase i) (fun x => c x + c (insert i x)/2) =
    ∑ x ∈ A.powerset, contribution i x (c x) := by
  let B := A.erase i
  have hn : i ∉ B := notMem_erase _ _
  have he : insert i B = A := insert_erase hi
  change weight B _ = _
  conv_rhs => rw [← he, split_sum hn, ← sum_add_distrib]
  unfold weight
  apply sum_congr rfl
  intro x hx
  have hix : i ∉ x := fun h => hn (mem_powerset.mp hx h)
  simp [contribution,hix,card_insert_of_notMem hix,add_div]

private lemma vertex_sum {A x : Finset ℕ} (hx : x ⊆ A) (m : ℕ)
    (hz : x = ∅ → m ≤ 1) :
    (∑ i ∈ A, contribution i x m) + (half m : ℚ) =
    ((A.card : ℚ)+1) * ((m : ℚ)/(x.card+1)) := by
  rw [← sum_sdiff hx]
  have hnear : (∑ i ∈ A \ x, contribution i x m) =
      ((A \ x).card : ℚ) * ((m : ℚ)/(x.card+1)) := by
    calc
      _ = ∑ _i ∈ A \ x, (m : ℚ)/(x.card+1) :=
        sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
      _ = _ := by simp
  have hfar : (∑ i ∈ x, contribution i x m) =
      (x.card : ℚ)*(((m/2 : ℕ) : ℚ)/x.card) := by
    calc
      _ = ∑ _i ∈ x, ((m/2 : ℕ) : ℚ)/x.card :=
        sum_congr rfl fun i hi => if_pos hi
      _ = _ := by simp
  rw [hnear,hfar,card_sdiff_of_subset hx,Nat.cast_sub (card_le_card hx)]
  by_cases h : x = ∅
  · subst x
    have hh : half m = m := by have := hz rfl; dsimp [half]; omega
    simp [hh]; ring
  · have hn : (x.card : ℚ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    have hp : (x.card : ℚ) + 1 ≠ 0 := by positivity
    have hh : ((m/2 : ℕ) : ℚ) + (half m : ℚ) = m := by
      exact_mod_cast (show m/2+half m=m by dsimp [half]; omega)
    rw [← hh]
    field_simp
    <;> ring

private lemma averaging (A : Finset ℕ) (c : Finset ℕ → ℕ) (hz : c ∅ ≤ 1) :
    (∑ i ∈ A, weight (A.erase i) (fun x => c x + c (insert i x)/2)) +
      (tot A (fun x => half (c x)) : ℚ) =
      ((A.card : ℚ)+1) * weight A c := by
  rw [sum_congr rfl fun i hi => compressed_sum hi c, sum_comm]
  unfold tot weight
  push_cast
  rw [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro x hx
  exact vertex_sum (mem_powerset.mp hx) (c x) (fun h => h ▸ hz)

private lemma initialPile {D r A : Finset ℕ} {f : Finset ℕ → Vertex}
    {c : Finset ℕ → ℕ} (t : ℕ) (h : t ≤ c ∅) :
    Can D r (face A f c) (pile (f ∅) t) := by
  apply Can.keep
  exact (pile_le h).trans (single_le_sum (f := fun x => pile (f x) (c x))
    (fun _ _ => zero_le) (by simp : ∅ ∈ A.powerset))

private lemma reciprocal {D r : Finset ℕ} (A : Finset ℕ) :
    ∀ f : Finset ℕ → Vertex, Down D r A f → ∀ c : Finset ℕ → ℕ,
      ¬ Can D r (face A f c) (pile (f ∅) 2) →
      weight A c ≤ weight A (fun _ => 1) := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro f H c h
    have hz : c ∅ ≤ 1 := by
      by_contra! he
      exact h (initialPile 2 he)
    have hu : tot A (fun x => half (c x)) ≤ 2^A.card := by
      by_contra! he
      exact h ((chung A f H c).2 he)
    have hf : ∀ i ∈ A, weight (A.erase i) (fun x => c x + c (insert i x)/2) ≤
        weight (A.erase i) (fun _ => 1) := by
      intro i hi
      let B := A.erase i
      have hn : i ∉ B := notMem_erase _ _
      have he : insert i B = A := insert_erase hi
      have HH : Down D r (insert i B) f := he.symm ▸ H
      apply ih B (erase_ssubset hi) f (lowerFace HH) _
      intro hc
      apply h
      have tr := transfer hn HH c (fun x => c (insert i x)/2) (fun _ _ => le_rfl)
      rw [he] at tr
      exact tr.trans (dropRight hc)
    have ha := averaging A c hz
    have hb := averaging A (fun _ => 1) (by decide)
    have hs := sum_le_sum hf
    have ht : (tot A (fun x => half (c x)) : ℚ) ≤ (2:ℚ)^A.card := by exact_mod_cast hu
    simp [tot,half] at hb
    apply le_of_mul_le_mul_left (a := (A.card : ℚ)+1) _ (by positivity)
    linarith only [ha,hb,hs,ht]

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_00580.main := by
  intro n hn r hr c m h
  let D := range (n-1)
  have H : Down D r D (cubeVertex r) := by
    intro x hx i hi hix
    exact Or.inr (Or.inr ⟨x,hx,i,hi,hix,Or.inr ⟨rfl,rfl⟩⟩)
  apply reciprocal D _ H c
  intro hc
  apply h
  apply dropRight
  apply hc.trans
  apply Can.move
  exact Or.inr (Or.inl ⟨rfl, by simp [cubeVertex]⟩)
