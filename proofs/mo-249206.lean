import OMAStatements.S_mo_249206
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.List.Rotate
import Mathlib.Tactic

namespace OMA.S_mo_249206

/-- The generator of the acting copy of ℤ swaps the two coordinates. -/
private abbrev V := Multiplicative (ℤ × ℤ)
private abbrev Z := Multiplicative ℤ

private def flipV : V ≃* V where
  toFun v := Multiplicative.ofAdd ((Multiplicative.toAdd v).2, (Multiplicative.toAdd v).1)
  invFun v := Multiplicative.ofAdd ((Multiplicative.toAdd v).2, (Multiplicative.toAdd v).1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def action : Z →* MulAut V where
  toFun k := if k.toAdd % 2 = 0 then 1 else flipV
  map_one' := rfl
  map_mul' k l := by
    change (if (k.toAdd + l.toAdd) % 2 = 0 then 1 else flipV) =
      (if k.toAdd % 2 = 0 then 1 else flipV) * (if l.toAdd % 2 = 0 then 1 else flipV)
    have h : flipV * flipV = 1 := by ext v <;> rfl
    by_cases hk : k.toAdd % 2 = 0 <;> by_cases hl : l.toAdd % 2 = 0
    all_goals
      have hk' : (k.toAdd + l.toAdd) % 2 = 0 ↔ (k.toAdd % 2 = l.toAdd % 2) := by omega
      simp [hk', hk, hl, h] <;> omega

private abbrev G := V ⋊[action] Z

private noncomputable instance : DecidableEq G := Classical.decEq G

private def elem (x y k : ℤ) : G := ⟨Multiplicative.ofAdd (x,y), Multiplicative.ofAdd k⟩

private def coords (g : G) : ℤ × ℤ × ℤ := (g.left.toAdd.1, g.left.toAdd.2, g.right.toAdd)

private theorem elem_coords (g : G) : elem (coords g).1 (coords g).2.1 (coords g).2.2 = g := rfl

private theorem coords_elem (x y k : ℤ) : coords (elem x y k) = (x,y,k) := rfl

private theorem elem_surj (g : G) : ∃ x y k : ℤ, elem x y k = g :=
  ⟨_, _, _, elem_coords g⟩

private theorem coords_inj : Function.Injective coords := by
  intro g h he
  rw [← elem_coords g, ← elem_coords h, he]

private theorem elem_mul (x y k u v l : ℤ) :
    elem x y k * elem u v l =
      if k % 2 = 0 then elem (x + u) (y + v) (k + l) else elem (x + v) (y + u) (k + l) := by
  apply coords_inj
  simp only [coords, SemidirectProduct.mul_left, SemidirectProduct.mul_right]
  change
    (x + ((action (Multiplicative.ofAdd k) (Multiplicative.ofAdd (u,v))).toAdd).1,
      y + ((action (Multiplicative.ofAdd k) (Multiplicative.ofAdd (u,v))).toAdd).2, k+l) = _
  have he : (action (Multiplicative.ofAdd k) (Multiplicative.ofAdd (u,v))).toAdd =
      if k % 2 = 0 then (u,v) else (v,u) := by
    change ((if k % 2 = 0 then (1 : MulAut V) else flipV) (Multiplicative.ofAdd (u,v))).toAdd = _
    split <;> rfl
  rw [he]
  split <;> rfl

private theorem elem_one : elem 0 0 0 = 1 := rfl

private theorem elem_inv (x y k : ℤ) :
    (elem x y k)⁻¹ = if k % 2 = 0 then elem (-x) (-y) (-k) else elem (-y) (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_ite, elem_mul, elem_mul]
  split <;> simp_all [elem_one]

private def a : G := elem 1 0 0
private def c : G := elem 0 1 0
private def b : G := elem 0 0 1
private def ai : G := elem (-1) 0 0
private def ci : G := elem 0 (-1) 0
private def bi : G := elem 0 0 (-1)
private noncomputable def S : Finset G := by classical exact {a, ai, b, bi}
private noncomputable def T : Finset G := by classical exact {a, ai, c, ci, b, bi}

private theorem memS (g : G) : g ∈ S ↔ g = a ∨ g = ai ∨ g = b ∨ g = bi := by
  classical
  simp [S]

private theorem memT (g : G) : g ∈ T ↔ g = a ∨ g = ai ∨ g = c ∨ g = ci ∨ g = b ∨ g = bi := by
  classical
  simp [T]

private theorem S_sub_T : S ⊆ T := by
  intro g hg
  simp only [memS, memT] at *
  tauto

private def normG (g : G) : ℕ :=
  (coords g).1.natAbs + (coords g).2.1.natAbs + (coords g).2.2.natAbs

private theorem norm_elem (x y k : ℤ) : normG (elem x y k) = x.natAbs + y.natAbs + k.natAbs := rfl

private theorem norm_one : normG (1 : G) = 0 := rfl

private theorem norm_inv (g : G) : normG g⁻¹ = normG g := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  rw [elem_inv]
  split <;> simp [norm_elem, add_comm]

private theorem norm_mul (g h : G) : normG (g * h) ≤ normG g + normG h := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  obtain ⟨u,v,l,rfl⟩ := elem_surj h
  rw [elem_mul]
  have h1 := Int.natAbs_add_le x u
  have h2 := Int.natAbs_add_le y v
  have h3 := Int.natAbs_add_le x v
  have h4 := Int.natAbs_add_le y u
  have h5 := Int.natAbs_add_le k l
  split <;> simp only [norm_elem] <;> omega

private theorem norm_gen (g : G) (hg : g ∈ T) : normG g = 1 := by
  rcases (memT g).mp hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem norm_prod_le {w : List G} (hw : ∀ s ∈ w, s ∈ T) : normG w.prod ≤ w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [List.prod_cons, List.length_cons]
    have h := norm_mul s w.prod
    rw [norm_gen s (hw s (List.mem_cons_self))] at h
    have := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    omega

private theorem wordLength_le {R : Finset G} {g : G} {w : List G}
    (hw : ∀ s ∈ w, s ∈ R) (hg : w.prod = g) : wordLength R g ≤ w.length :=
  Nat.sInf_le ⟨w, hw, hg, rfl⟩

private theorem norm_le_wordLength {R : Finset G} (hR : R ⊆ T)
    {g : G} (h : ∃ w : List G, (∀ s ∈ w, s ∈ R) ∧ w.prod = g) : normG g ≤ wordLength R g := by
  obtain ⟨w, hw, hg⟩ := h
  have hex : {n | ∃ w : List G, (∀ s ∈ w, s ∈ R) ∧ w.prod = g ∧ w.length = n}.Nonempty :=
    ⟨w.length, w, hw, hg, rfl⟩
  obtain ⟨v, hv, hvp, hvl⟩ := Nat.sInf_mem hex
  unfold wordLength
  rw [← hvl, ← hvp]
  exact norm_prod_le (fun s hs => hR (hv s hs))

end OMA.S_mo_249206

namespace OMA.S_mo_249206

private def ax (i : ℤ) : G := elem i 0 0
private def cy (i : ℤ) : G := elem 0 i 0
private def bz (i : ℤ) : G := elem 0 0 i

private theorem ax_add (m n : ℤ) : ax m * ax n = ax (m + n) := by simp [ax, elem_mul]
private theorem cy_add (m n : ℤ) : cy m * cy n = cy (m + n) := by simp [cy, elem_mul]
private theorem bz_add (m n : ℤ) : bz m * bz n = bz (m + n) := by simp [bz, elem_mul]

private theorem normal_prod (x y k : ℤ) : ax x * cy y * bz k = elem x y k := by
  simp [ax, cy, bz, elem_mul]

private theorem conj_a (n : ℤ) : b * ax n * bi = cy n := by
  norm_num [b, bi, ax, cy, elem_mul]

private def signed (r : ℤ → G) (i : ℤ) : List G :=
  if 0 ≤ i then List.replicate i.natAbs (r 1) else List.replicate i.natAbs (r (-1))

private theorem signed_length (r : ℤ → G) (i : ℤ) : (signed r i).length = i.natAbs := by
  simp [signed, apply_ite]

private theorem signed_mem {r : ℤ → G} {i : ℤ} {s : G} (hs : s ∈ signed r i) :
    s = r 1 ∨ s = r (-1) := by
  unfold signed at hs
  split at hs
  · exact Or.inl (List.eq_of_mem_replicate hs)
  · exact Or.inr (List.eq_of_mem_replicate hs)

private theorem prod_replicate_axis (r : ℤ → G) (h0 : r 0 = 1)
    (ha : ∀ m n, r m * r n = r (m + n)) (j : ℤ) (n : ℕ) :
    (List.replicate n (r j)).prod = r (j * n) := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [List.replicate_succ, List.prod_cons, ih, ha]
    congr 1
    push_cast
    ring

private theorem signed_prod (r : ℤ → G) (h0 : r 0 = 1)
    (ha : ∀ m n, r m * r n = r (m + n)) (i : ℤ) : (signed r i).prod = r i := by
  unfold signed
  split <;> rw [prod_replicate_axis r h0 ha] <;> congr 1 <;> omega

private theorem signed_ax (x : ℤ) : (signed ax x).prod = ax x := signed_prod ax rfl ax_add x
private theorem signed_cy (y : ℤ) : (signed cy y).prod = cy y := signed_prod cy rfl cy_add y
private theorem signed_bz (k : ℤ) : (signed bz k).prod = bz k := signed_prod bz rfl bz_add k

private def normal (x y k : ℤ) : List G := signed ax x ++ signed cy y ++ signed bz k

private theorem normal_eval (x y k : ℤ) : (normal x y k).prod = elem x y k := by
  simp only [normal, List.prod_append, signed_ax, signed_cy, signed_bz, normal_prod]

private theorem normal_length (x y k : ℤ) : (normal x y k).length = normG (elem x y k) := by
  simp [normal, signed_length, norm_elem, add_assoc]

private theorem signed_ax_mem {x : ℤ} {s : G} (hs : s ∈ signed ax x) : s ∈ S := by
  have h := signed_mem hs
  exact (memS s).mpr (h.elim Or.inl (fun hs' => Or.inr (Or.inl hs')))

private theorem signed_bz_mem {x : ℤ} {s : G} (hs : s ∈ signed bz x) : s ∈ S := by
  have h := signed_mem hs
  exact (memS s).mpr (Or.inr (Or.inr h))

private theorem normal_mem (x y k : ℤ) (s : G) (hs : s ∈ normal x y k) : s ∈ T := by
  simp only [normal, List.mem_append, or_assoc] at hs
  rcases hs with h | h | h
  · exact S_sub_T (signed_ax_mem h)
  · rcases signed_mem h with h | h
    · exact (memT s).mpr (Or.inr (Or.inr (Or.inl h)))
    · exact (memT s).mpr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact S_sub_T (signed_bz_mem h)

private theorem generated_S (g : G) : ∃ w : List G, (∀ s ∈ w, s ∈ S) ∧ w.prod = g := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  refine ⟨signed ax x ++ [b] ++ signed ax y ++ [bi] ++ signed bz k, ?_, ?_⟩
  · intro s hs
    simp only [List.mem_append, List.mem_singleton, or_assoc] at hs
    rcases hs with ha | hb | ha | hb | hk
    · exact signed_ax_mem ha
    · exact (memS s).mpr (Or.inr (Or.inr (Or.inl hb)))
    · exact signed_ax_mem ha
    · exact (memS s).mpr (Or.inr (Or.inr (Or.inr hb)))
    · exact signed_bz_mem hk
  · simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      signed_ax, signed_bz]
    rw [mul_assoc (ax x) b, mul_assoc (ax x) (b * ax y), conj_a, normal_prod]

private theorem generated_T (g : G) : ∃ w : List G, (∀ s ∈ w, s ∈ T) ∧ w.prod = g := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  exact ⟨normal x y k, normal_mem x y k, normal_eval x y k⟩

private theorem length_T (g : G) : wordLength T g = normG g := by
  apply le_antisymm _ (norm_le_wordLength (fun _ h => h) (generated_T g))
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  rw [← normal_length x y k]
  exact wordLength_le (normal_mem x y k) (normal_eval x y k)

private theorem gen_inv : a⁻¹ = ai ∧ ai⁻¹ = a ∧ c⁻¹ = ci ∧ ci⁻¹ = c ∧ b⁻¹ = bi ∧ bi⁻¹ = b := by
  norm_num [a, ai, c, ci, b, bi, elem_inv]

private theorem marking_S : IsMarking S := by
  refine ⟨?_, ?_, generated_S⟩
  · intro h
    have := norm_gen 1 (S_sub_T h)
    rw [norm_one] at this
    contradiction
  · intro s hs
    rcases (memS s).mp hs with rfl | rfl | rfl | rfl <;> simp [memS, gen_inv]

private theorem marking_T : IsMarking T := by
  refine ⟨?_, ?_, generated_T⟩
  · intro h
    have := norm_gen 1 h
    rw [norm_one] at this
    contradiction
  · intro s hs
    rcases (memT s).mp hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [memT, gen_inv]

end OMA.S_mo_249206

namespace OMA.S_mo_249206

private theorem coords_mul (g h : G) :
    coords (g * h) = ((coords g).1 + (if (coords g).2.2 % 2 = 0 then (coords h).1 else (coords h).2.1),
      (coords g).2.1 + (if (coords g).2.2 % 2 = 0 then (coords h).2.1 else (coords h).1),
      (coords g).2.2 + (coords h).2.2) := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  obtain ⟨u,v,l,rfl⟩ := elem_surj h
  rw [elem_mul]
  split <;> simp_all [coords_elem]

private def charge (g : G) : ℤ := (coords g).1 + (coords g).2.1 + (coords g).2.2

private theorem charge_mul (g h : G) : charge (g*h) = charge g + charge h := by
  unfold charge
  rw [coords_mul]
  split <;> simp_all <;> omega

private theorem neg_word {w : List G} (hw : ∀ s ∈ w, s ∈ S)
    (he : charge w.prod = -(w.length : ℤ)) :
    ∀ s ∈ w, s = ai ∨ s = bi := by
  have charge_ge : ∀ v : List G, (∀ s ∈ v, s ∈ S) → -(v.length : ℤ) ≤ charge v.prod := by
    intro v
    induction v with
    | nil => intro _; decide
    | cons s v ih =>
      intro hv
      have ht := ih (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      have hs : -1 ≤ charge s := by
        rcases (memS s).mp (hv s List.mem_cons_self) with rfl | rfl | rfl | rfl <;> decide
      simp only [List.prod_cons, List.length_cons, charge_mul, Nat.cast_add, Nat.cast_one]
      omega
  induction w with
  | nil => simp
  | cons s w ih =>
    have hw' : ∀ t ∈ w, t ∈ S := fun t ht => hw t (List.mem_cons_of_mem _ ht)
    have ht := charge_ge w hw'
    simp only [List.prod_cons, List.length_cons, charge_mul, Nat.cast_add, Nat.cast_one] at he
    have hs : charge s = -1 := by
      rcases (memS s).mp (hw s List.mem_cons_self) with rfl | rfl | rfl | rfl
      · have hh : charge a = 1 := by decide
        omega
      · rfl
      · have hh : charge b = 1 := by decide
        omega
      · rfl
    have hhead : s = ai ∨ s = bi := by
      rcases (memS s).mp (hw s List.mem_cons_self) with rfl | rfl | rfl | rfl
      · have hh : charge a = 1 := by decide
        omega
      · exact Or.inl rfl
      · have hh : charge b = 1 := by decide
        omega
      · exact Or.inr rfl
    intro t h
    rcases List.mem_cons.mp h with rfl | ht'
    · exact hhead
    · exact ih hw' (by omega) _ ht'

private theorem ai_ne_bi : ai ≠ bi := by
  intro h
  have h' := congrArg coords h
  change ((-1 : ℤ), (0 : ℤ), (0 : ℤ)) = (0,0,-1) at h'
  simp at h'

private theorem neg_count {w : List G} (hw : ∀ s ∈ w, s = ai ∨ s = bi) :
    (coords w.prod).2.2 = -(w.count bi : ℤ) := by
  classical
  induction w with
  | nil => rfl
  | cons s w ih =>
    have hh := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    simp only [List.prod_cons, coords_mul, hh, List.count_cons, beq_iff_eq]
    rcases hw s List.mem_cons_self with rfl | rfl
    · have he : (coords ai).2.2 = 0 := rfl
      simp [ai_ne_bi, he]
    · have he : (coords bi).2.2 = -1 := rfl
      simp [he]

private theorem all_ai {w : List G} (hw : ∀ s ∈ w, s = ai ∨ s = bi) (hn : bi ∉ w) :
    w = List.replicate w.length ai := by
  apply List.eq_replicate_of_mem
  intro s hs
  rcases hw s hs with h | rfl
  · exact h
  · exact (hn hs).elim

private theorem split_bi {w : List G} (hw : ∀ s ∈ w, s = ai ∨ s = bi) (hn : bi ∈ w) :
    ∃ p : ℕ, ∃ v : List G, w = List.replicate p ai ++ bi :: v ∧
      (∀ s ∈ v, s = ai ∨ s = bi) := by
  induction w with
  | nil => simp at hn
  | cons s w ih =>
    have hw' : ∀ t ∈ w, t = ai ∨ t = bi := fun t ht => hw t (List.mem_cons_of_mem _ ht)
    rcases hw s List.mem_cons_self with rfl | rfl
    · obtain ⟨p,v,he,hv⟩ := ih hw' ((List.mem_cons.mp hn).resolve_left (Ne.symm ai_ne_bi))
      exact ⟨p+1,v,by simp [List.replicate_succ, he],hv⟩
    · exact ⟨0,w,rfl,hw'⟩

private theorem rep_ai (n : ℕ) : (List.replicate n ai).prod = ax (-(n : ℤ)) := by
  change (List.replicate n (ax (-1))).prod = _
  simpa using prod_replicate_axis ax rfl ax_add (-1) n

private def block (p : ℕ) : List G := List.replicate p ai

private theorem block_mem (p : ℕ) (s : G) (hs : s ∈ block p) : s ∈ S :=
  (memS s).mpr (Or.inr (Or.inl (List.eq_of_mem_replicate hs)))

private theorem one_bi_eval (p q : ℕ) :
    (block p ++ bi :: block q).prod = elem (-(p : ℤ)) (-(q : ℤ)) (-1) := by
  simp only [block, List.prod_append, List.prod_cons, rep_ai]
  norm_num [bi, ax, elem_mul]

private theorem two_bi_eval (p q r : ℕ) :
    (block p ++ bi :: (block q ++ bi :: block r)).prod =
      elem (-(p : ℤ) - r) (-(q : ℤ)) (-2) := by
  rw [List.prod_append, List.prod_cons, one_bi_eval]
  simp only [block, rep_ai]
  norm_num [bi, ax, elem_mul, sub_eq_add_neg]

/-- The shortest words for the two inverse endpoints are determined by the placements of one or two copies of the acting generator. -/
private theorem word_one (n : ℕ) :
    geodesics S (elem n 1 1) = {block 1 ++ bi :: block n} := by
  classical
  have hinv : (elem n 1 1)⁻¹ = elem (-1) (-(n : ℤ)) (-1) := by norm_num [elem_inv]
  have hn : normG (elem (-1) (-(n : ℤ)) (-1)) = n+2 := by
    simp [norm_elem]
    omega
  have hprod := one_bi_eval 1 n
  have hmem : ∀ s ∈ block 1 ++ bi :: block n, s ∈ S := by
    intro s hs
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | hs
    · exact block_mem _ _ hs
    · simp [memS]
    · exact block_mem _ _ hs
  have hlen : wordLength S (elem n 1 1)⁻¹ = n+2 := by
    rw [hinv]
    apply le_antisymm _ (hn ▸ norm_le_wordLength S_sub_T (generated_S _))
    have hu := wordLength_le hmem hprod
    simp [block] at hu
    omega
  ext w
  constructor
  · rintro ⟨hw, hp, hl⟩
    rw [hinv] at hp
    have hz : (coords w.prod).2.2 = -1 := by rw [hp]; rfl
    have hc : charge w.prod = -(w.length : ℤ) := by
      rw [hp, hl, hlen]
      simp [charge, coords_elem]
      ring
    have hneg := neg_word hw hc
    have hcnt := neg_count hneg
    rw [hz] at hcnt
    have hm : bi ∈ w := by
      by_contra hab
      rw [List.count_eq_zero_of_not_mem hab, Nat.cast_zero, neg_zero] at hcnt
      omega
    obtain ⟨p,v,rfl,hv⟩ := split_bi hneg hm
    have hv0 : bi ∉ v := by
      simp [List.count_append, List.count_replicate, ai_ne_bi] at hcnt
      apply List.count_eq_zero.mp
      omega
    rw [all_ai hv hv0] at hp ⊢
    change (block p ++ bi :: block v.length).prod = _ at hp
    rw [one_bi_eval] at hp
    have hpc := congrArg coords hp
    simp only [coords_elem, Prod.mk.injEq] at hpc
    have hp1 : p = 1 := by omega
    have hq : v.length = n := by omega
    simp [hp1, hq, block]
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    exact ⟨hmem, hprod.trans hinv.symm, by simp [block, hlen]⟩

private theorem word_two (n : ℕ) :
    geodesics S (elem 1 n 2) =
      {block 1 ++ bi :: (block n ++ [bi]), bi :: (block n ++ bi :: block 1)} := by
  classical
  let w₁ := block 1 ++ bi :: (block n ++ [bi])
  let w₂ := bi :: (block n ++ bi :: block 1)
  have hinv : (elem 1 n 2)⁻¹ = elem (-1) (-(n : ℤ)) (-2) := by norm_num [elem_inv]
  have hn : normG (elem (-1) (-(n : ℤ)) (-2)) = n+3 := by
    simp [norm_elem]
    omega
  have hprod : w₁.prod = elem (-1) (-(n : ℤ)) (-2) := by
    simpa [w₁, block] using two_bi_eval 1 n 0
  have hprod₂ : w₂.prod = elem (-1) (-(n : ℤ)) (-2) := by
    simpa [w₂, block] using two_bi_eval 0 n 1
  have hwmem : ∀ {p q r : ℕ}, ∀ s ∈ block p ++ bi :: (block q ++ bi :: block r), s ∈ S := by
    intro p q r s hs
    simp only [List.mem_append, List.mem_cons] at hs
    rcases hs with hs | rfl | hs | rfl | hs
    · exact block_mem _ _ hs
    · simp [memS]
    · exact block_mem _ _ hs
    · simp [memS]
    · exact block_mem _ _ hs
  have hmem : ∀ s ∈ w₁, s ∈ S := by simpa [w₁, block] using @hwmem 1 n 0
  have hmem₂ : ∀ s ∈ w₂, s ∈ S := by simpa [w₂, block] using @hwmem 0 n 1
  have hlen : wordLength S (elem 1 n 2)⁻¹ = n+3 := by
    rw [hinv]
    apply le_antisymm _ (hn ▸ norm_le_wordLength S_sub_T (generated_S _))
    have hu := wordLength_le hmem hprod
    simp [w₁, block] at hu
    omega
  change geodesics S _ = {w₁,w₂}
  ext w
  constructor
  · rintro ⟨hw, hp, hl⟩
    rw [hinv] at hp
    have hz : (coords w.prod).2.2 = -2 := by rw [hp]; rfl
    have hc : charge w.prod = -(w.length : ℤ) := by
      rw [hp, hl, hlen]
      simp [charge, coords_elem]
      ring
    have hneg := neg_word hw hc
    have hcnt := neg_count hneg
    rw [hz] at hcnt
    have hm : bi ∈ w := by
      by_contra hab
      rw [List.count_eq_zero_of_not_mem hab, Nat.cast_zero, neg_zero] at hcnt
      omega
    obtain ⟨p,v,rfl,hv⟩ := split_bi hneg hm
    have hcntv : v.count bi = 1 := by
      simp [List.count_append, List.count_replicate, ai_ne_bi] at hcnt
      omega
    have hmv : bi ∈ v := by
      by_contra hab
      rw [List.count_eq_zero_of_not_mem hab] at hcntv
      omega
    obtain ⟨q,u,rfl,hu⟩ := split_bi hv hmv
    have hu0 : bi ∉ u := by
      simp [List.count_append, List.count_replicate, ai_ne_bi] at hcntv
      apply List.count_eq_zero.mp
      omega
    rw [all_ai hu hu0] at hp ⊢
    change (block p ++ bi :: (block q ++ bi :: block u.length)).prod = _ at hp
    rw [two_bi_eval] at hp
    have hpc := congrArg coords hp
    simp only [coords_elem, Prod.mk.injEq] at hpc
    have hq : q = n := by omega
    have ht : p = 0 ∧ u.length = 1 ∨ p = 1 ∧ u.length = 0 := by omega
    rcases ht with ⟨hp,hu⟩ | ⟨hp,hu⟩ <;> simp [hp, hq, hu, w₁, w₂, block]
  · intro hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact ⟨hmem, hprod.trans hinv.symm, by simp [w₁, block, hlen]⟩
    · rw [Set.mem_singleton_iff] at hw
      subst w
      exact ⟨hmem₂, hprod₂.trans hinv.symm, by simp [w₂, block, hlen]⟩

private theorem bad_S : ¬ InClassC S := by
  intro h
  obtain ⟨C, hC, hh⟩ := h b
  have hb : bi ∈ S := by simp [memS]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * C)
  have hm : b * elem n 1 1 = elem 1 n 2 := by norm_num [b, elem_mul]
  have he : elem n 1 1 ≠ 1 := by
    intro h
    have hz := congrArg (fun g => (coords g).2.2) h
    change (1 : ℤ) = 0 at hz
    omega
  have hi : elem n 1 1 ≠ b⁻¹ := by
    intro h
    rw [gen_inv.2.2.2.2.1] at h
    have hz := congrArg (fun g => (coords g).2.2) h
    change (1 : ℤ) = -1 at hz
    omega
  have hbound := hh bi hb (elem n 1 1) he hi
  rw [hm] at hbound
  have hp₁ : proportion S (elem n 1 1) bi = 0 := by
    unfold proportion
    rw [word_one]
    have hx : {w ∈ ({block 1 ++ bi :: block n} : Set (List G)) | w.head? = some bi} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact fun h => ai_ne_bi (Option.some.inj h)
    rw [hx]
    simp
  have hp₂ : proportion S (elem 1 n 2) bi = 1 / 2 := by
    unfold proportion
    rw [word_two]
    let v : List G := bi :: (block n ++ bi :: block 1)
    let w : List G := block 1 ++ bi :: (block n ++ [bi])
    have hx : {u ∈ ({w,v} : Set (List G)) | u.head? = some bi} = {v} := by
      ext u
      constructor
      · rintro ⟨hu,hhead⟩
        rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact (ai_ne_bi (Option.some.inj hhead)).elim
        · exact hu
      · intro hu
        rw [Set.mem_singleton_iff] at hu
        subst u
        exact ⟨by simp, rfl⟩
    change (↑({u ∈ ({w,v} : Set (List G)) | u.head? = some bi}.ncard) : ℝ) /
      ↑(({w,v} : Set (List G)).ncard) = _
    rw [hx, Set.ncard_singleton, Set.ncard_pair (show w ≠ v from fun he => ai_ne_bi (Option.some.inj (congrArg List.head? he)))]
    norm_num
  have hL : n+2 ≤ wordLength S (elem n 1 1) := by
    have := norm_le_wordLength S_sub_T (generated_S (elem n 1 1))
    simp [norm_elem] at this
    omega
  rw [hp₁, hp₂, sub_zero, abs_of_nonneg (by norm_num)] at hbound
  have hpos : (0 : ℝ) < wordLength S (elem n 1 1) := by exact_mod_cast (by omega : 0 < wordLength S (elem n 1 1))
  have hh' := (le_div_iff₀ hpos).mp hbound
  have hn' : (n : ℝ) + 2 ≤ wordLength S (elem n 1 1) := by exact_mod_cast hL
  linarith

end OMA.S_mo_249206

namespace OMA.S_mo_249206

private theorem norm_distance (x y k u v l : ℤ) :
    normG ((elem x y k)⁻¹ * elem u v l) =
      (u-x).natAbs + (v-y).natAbs + (l-k).natAbs := by
  by_cases hk : k % 2 = 0
  · have hn : -k % 2 = 0 := by omega
    simp only [elem_inv, if_pos hk, elem_mul, if_pos hn, norm_elem]
    congr 2 <;> omega
  · have hn : -k % 2 ≠ 0 := by omega
    simp only [elem_inv, if_neg hk, elem_mul, if_neg hn, norm_elem]
    rw [add_comm ((-y + v).natAbs) ((-x + u).natAbs)]
    congr 2 <;> omega

/-- Each coordinate of a normal-form prefix is the signed part of its block already traversed. -/
private def clip (i : ℤ) (n : ℕ) : ℤ :=
  if 0 ≤ i then (min n i.natAbs : ℕ) else -(min n i.natAbs : ℕ)

private theorem take_signed (r : ℤ → G) (i : ℤ) (n : ℕ) :
    (signed r i).take n = signed r (clip i n) := by
  by_cases hi : 0 ≤ i
  · have hp : 0 ≤ clip i n := by simp [clip, hi]
    have hm : (clip i n).natAbs = min n i.natAbs := by rw [clip, if_pos hi]; exact Int.natAbs_natCast _
    simp [signed, hi, hp, hm]
  · by_cases h : min n i.natAbs = 0
    · simp [clip, signed, hi, h]
    · have hp : ¬ 0 ≤ clip i n := by simp [clip, hi]; omega
      have hm : (clip i n).natAbs = min n i.natAbs := by rw [clip, if_neg hi, Int.natAbs_neg]; exact Int.natAbs_natCast _
      simp [signed, hi, hp, hm]

private theorem clip_dist (i j : ℤ) (n m : ℕ) :
    (clip j m - clip i n).natAbs ≤ (j - i).natAbs + (max n m - min n m) := by
  unfold clip
  split <;> split <;> omega

private theorem prefix_normal (x y k : ℤ) (n : ℕ) :
    ((normal x y k).take n).prod =
      elem (clip x n) (clip y (n-x.natAbs)) (clip k (n-x.natAbs-y.natAbs)) := by
  simp only [normal, List.take_append, List.length_append, signed_length, take_signed,
    List.prod_append, signed_ax, signed_cy, signed_bz, Nat.sub_sub, normal_prod]

private def run (r : ℤ → G) : RegularExpression G :=
  (RegularExpression.char (r 1)).star + (RegularExpression.char (r (-1))).star

private theorem mem_char_star (s : G) (w : List G) :
    w ∈ (RegularExpression.char s).star.matches' ↔ ∃ n : ℕ, w = List.replicate n s := by
  rw [RegularExpression.matches', Language.mem_kstar]
  constructor
  · rintro ⟨u, rfl, hu⟩
    have h : u = List.replicate u.length [s] := by
      apply List.eq_replicate_of_mem
      intro t ht
      exact Set.mem_singleton_iff.mp (hu t ht)
    refine ⟨u.length, ?_⟩
    conv_lhs => rw [h]
    generalize u.length = n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  · rintro ⟨n, rfl⟩
    refine ⟨List.replicate n [s], ?_, ?_⟩
    · induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ← ih]
    · intro v hv
      exact Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hv)

private theorem mem_run (r : ℤ → G) (w : List G) :
    w ∈ (run r).matches' ↔ ∃ i : ℤ, w = signed r i := by
  rw [run, RegularExpression.matches'_add, Language.mem_add, mem_char_star, mem_char_star]
  constructor
  · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ⟨n, by simp [signed]⟩
    · cases n with
      | zero => exact ⟨0, rfl⟩
      | succ n =>
        refine ⟨-((n+1 : ℕ) : ℤ), ?_⟩
        rw [signed, if_neg (show ¬ 0 ≤ -((n+1 : ℕ) : ℤ) by omega), Int.natAbs_neg]
        rfl
  · rintro ⟨i, rfl⟩
    unfold signed
    split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩

private def language : RegularExpression G := run ax * run cy * run bz

private theorem mem_language (w : List G) :
    w ∈ language.matches' ↔ ∃ x y k : ℤ, w = normal x y k := by
  simp only [language, RegularExpression.matches'_mul, Language.mem_mul, mem_run]
  constructor
  · rintro ⟨_, ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩, _, ⟨k,rfl⟩, rfl⟩
    exact ⟨x,y,k,rfl⟩
  · rintro ⟨x,y,k,rfl⟩
    exact ⟨_, ⟨_, ⟨x,rfl⟩, _, ⟨y,rfl⟩, rfl⟩, _, ⟨k,rfl⟩, rfl⟩

private theorem abs_distance (x y : ℤ) :
    max x.natAbs y.natAbs - min x.natAbs y.natAbs ≤ (y-x).natAbs := by omega

private theorem sub_distance (n m p q : ℕ) :
    max (n-p) (m-q) - min (n-p) (m-q) ≤
      (max n m - min n m) + (max p q - min p q) := by omega

private theorem automatic_G : Automatic (G := G) := by
  refine ⟨T, marking_T, language, 3, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨x,y,k,rfl⟩ := (mem_language w).mp hw
    exact normal_mem x y k
  · intro g
    obtain ⟨x,y,k,rfl⟩ := elem_surj g
    exact ⟨normal x y k, (mem_language _).mpr ⟨x,y,k,rfl⟩, normal_eval x y k⟩
  · intro u hu v hv s hs he n
    obtain ⟨x,y,k,rfl⟩ := (mem_language u).mp hu
    obtain ⟨p,q,l,rfl⟩ := (mem_language v).mp hv
    rw [normal_eval, normal_eval] at he
    have hd : (p-x).natAbs + (q-y).natAbs + (l-k).natAbs ≤ 1 := by
      rw [← norm_distance, ← he, inv_mul_cancel_left]
      rcases hs with rfl | hs
      · simp [norm_one]
      · simp [norm_gen _ hs]
    rw [length_T, prefix_normal, prefix_normal, norm_distance]
    have hx := clip_dist x p n n
    have hy := clip_dist y q (n-x.natAbs) (n-p.natAbs)
    have hk := clip_dist k l (n-x.natAbs-y.natAbs) (n-p.natAbs-q.natAbs)
    have hxy := sub_distance n n x.natAbs p.natAbs
    simp only [max_self, min_self, Nat.sub_self, zero_add] at hx hy hxy
    have hy' := hy.trans (Nat.add_le_add_left (hxy.trans (abs_distance x p)) _)
    have hkk := sub_distance (n-x.natAbs) (n-p.natAbs) y.natAbs q.natAbs
    have hk' := hk.trans (Nat.add_le_add_left
      (hkk.trans (Nat.add_le_add (hxy.trans (abs_distance x p)) (abs_distance y q))) _)
    clear hy hk hxy hkk
    omega

private theorem growth_G : PolynomialGrowth S := by
  refine ⟨8, 3, ?_⟩
  intro n
  let D := {g : G | wordLength S g ≤ n}
  have hn (g : D) : normG (g : G) ≤ n :=
    (norm_le_wordLength S_sub_T (generated_S g)).trans g.property
  have hx (g : D) : (coords g).1.natAbs ≤ n := by
    have h := hn g
    unfold normG at h
    omega
  have hy (g : D) : (coords g).2.1.natAbs ≤ n := by
    have h := hn g
    unfold normG at h
    omega
  have hk (g : D) : (coords g).2.2.natAbs ≤ n := by
    have h := hn g
    unfold normG at h
    omega
  let f : D → Fin (2*n+1) × Fin (2*n+1) × Fin (2*n+1) :=
    fun g => ⟨⟨((coords g).1+n).toNat, by have := hx g; omega⟩,
      ⟨((coords g).2.1+n).toNat, by have := hy g; omega⟩,
      ⟨((coords g).2.2+n).toNat, by have := hk g; omega⟩⟩
  have hf : Function.Injective f := by
    intro g h he
    have hx' := congrArg (fun p => p.1.val) he
    have hy' := congrArg (fun p => p.2.1.val) he
    have hk' := congrArg (fun p => p.2.2.val) he
    change ((coords g).1+n).toNat = ((coords h).1+n).toNat at hx'
    change ((coords g).2.1+n).toNat = ((coords h).2.1+n).toNat at hy'
    change ((coords g).2.2+n).toNat = ((coords h).2.2+n).toNat at hk'
    apply Subtype.ext
    apply coords_inj
    have := hx g; have := hx h
    have := hy g; have := hy h
    have := hk g; have := hk h
    ext <;> omega
  classical
  let := Fintype.ofInjective f hf
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  change D.encard ≤ _
  rw [← Set.coe_fintypeCard]
  exact_mod_cast hcard.trans (by nlinarith)

end OMA.S_mo_249206

namespace OMA.S_mo_249206

@[local simp] private theorem elem_eq (a b c x y z : ℤ) :
    elem a b c = elem x y z ↔ a = x ∧ b = y ∧ c = z := by
  constructor
  · intro h
    simpa only [coords_elem, Prod.mk.injEq] using congrArg coords h
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

private def swap (g : G) : G := elem (coords g).2.1 (coords g).1 (coords g).2.2

private theorem swap_inv (g : G) : swap (swap g) = g := elem_coords g

private theorem swap_mem (g : G) : swap g ∈ T ↔ g ∈ T := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  simp only [swap, coords_elem, memT, a, ai, c, ci, b, bi, elem_eq]
  tauto

/-- Transport the letters to fixed lattice coordinates. The first letter is unchanged. -/
private def flatten : List G → List G
  | [] => []
  | s :: w =>
    s :: if (coords s).2.2 % 2 = 0 then flatten w else (flatten w).map swap

private theorem flatten_map (w : List G) : flatten (w.map swap) = (flatten w).map swap := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [List.map_cons, flatten, swap, coords_elem, ih]
    split <;> rfl

private theorem flatten_inv (w : List G) : flatten (flatten w) = w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    by_cases h : (coords s).2.2 % 2 = 0
    · simp [flatten, h, ih]
    · simp only [flatten, if_neg h, flatten_map, ih, List.map_map]
      have he : swap ∘ swap = id := funext swap_inv
      rw [he, List.map_id]

private theorem flatten_mem (w : List G) :
    (∀ s ∈ flatten w, s ∈ T) ↔ (∀ s ∈ w, s ∈ T) := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    simp only [flatten, List.forall_mem_cons]
    split
    · exact and_congr_right (fun _ => ih)
    · simpa only [List.forall_mem_map, swap_mem] using and_congr_right (fun _ : t ∈ T => ih)

private theorem flatten_length (w : List G) : (flatten w).length = w.length := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [flatten, List.length_cons, List.length_cons]
    split <;> simp [ih]

private theorem flatten_head (w : List G) : (flatten w).head? = w.head? := by
  cases w <;> rfl

private def sumCoords (w : List G) : ℤ × ℤ × ℤ := (w.map coords).sum

private theorem sum_swap (w : List G) :
    sumCoords (w.map swap) = ((sumCoords w).2.1, (sumCoords w).1, (sumCoords w).2.2) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [List.map_cons, sumCoords, List.sum_cons] at ih ⊢
    rw [ih]
    rfl

private theorem flatten_sum (w : List G) : sumCoords (flatten w) = coords w.prod := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [flatten, List.prod_cons, coords_mul]
    by_cases h : (coords s).2.2 % 2 = 0
    · simp only [if_pos h, sumCoords, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      rfl
    · simp only [if_neg h]
      change coords s + sumCoords ((flatten w).map swap) = _
      rw [sum_swap, ih]
      rfl

private theorem counts_length {w : List G} (hw : ∀ s ∈ w, s ∈ T) :
    w.length = w.count a + w.count ai + w.count c + w.count ci + w.count b + w.count bi := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    rcases (memT s).mp (hw _ List.mem_cons_self) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [a, ai, c, ci, b, bi] at h ⊢ <;> omega

private theorem counts_sum {w : List G} (hw : ∀ s ∈ w, s ∈ T) :
    sumCoords w = ((w.count a : ℤ) - w.count ai, (w.count c : ℤ) - w.count ci,
      (w.count b : ℤ) - w.count bi) := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    have h := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    change coords s + sumCoords w = _
    rw [h]
    rcases (memT s).mp (hw _ List.mem_cons_self) with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [a, ai, c, ci, b, bi, coords_elem, Prod.add_def] <;> omega

private theorem minimal_counts {w : List G} {x y k : ℤ} (hw : ∀ s ∈ w, s ∈ T)
    (he : sumCoords w = (x,y,k)) (hl : w.length = x.natAbs + y.natAbs + k.natAbs) :
    w.count a = x.toNat ∧ w.count ai = (-x).toNat ∧
      w.count c = y.toNat ∧ w.count ci = (-y).toNat ∧
      w.count b = k.toNat ∧ w.count bi = (-k).toNat := by
  have hd := counts_sum hw
  rw [he] at hd
  simp only [Prod.mk.injEq] at hd
  have hl' := counts_length hw
  have hab (p q : ℕ) (i : ℤ) (h : i = (p : ℤ)-q) : i.natAbs ≤ p+q := by omega
  have hx := hab _ _ _ hd.1
  have hy := hab _ _ _ hd.2.1
  have hk := hab _ _ _ hd.2.2
  have hh (p q : ℕ) (i : ℤ) (h : i = (p : ℤ)-q) (hs : i.natAbs = p+q) :
      p = i.toNat ∧ q = (-i).toNat := by omega
  exact ⟨(hh _ _ _ hd.1 (by omega)).1, (hh _ _ _ hd.1 (by omega)).2,
    (hh _ _ _ hd.2.1 (by omega)).1, (hh _ _ _ hd.2.1 (by omega)).2,
    (hh _ _ _ hd.2.2 (by omega)).1, (hh _ _ _ hd.2.2 (by omega)).2⟩

private theorem sum_normal (x y k : ℤ) : sumCoords (normal x y k) = (x,y,k) := by
  have hf : flatten (normal x y k) = normal x y k := by
    have neutral (u v : List G) (hu : ∀ s ∈ u, (coords s).2.2 % 2 = 0) :
        flatten (u ++ v) = u ++ flatten v := by
      induction u with
      | nil => rfl
      | cons s u ih =>
        simp only [List.cons_append, flatten, if_pos (hu s List.mem_cons_self),
          ih (fun t ht => hu t (List.mem_cons_of_mem _ ht))]
    have hz (w : List G) (hw : ∀ s ∈ w, ∃ i, s = bz i) : flatten w = w := by
      induction w with
      | nil => rfl
      | cons s w ih =>
        have hi := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
        have hmap : w.map swap = w := by
          calc
            w.map swap = w.map id := by
              apply List.map_congr_left
              intro t ht
              obtain ⟨i,rfl⟩ := hw t (List.mem_cons_of_mem _ ht)
              rfl
            _ = w := List.map_id w
        simp [flatten, hi, hmap]
    unfold normal
    rw [neutral]
    · congr 1
      apply hz
      intro s hs
      rcases signed_mem hs with h | h
      · exact ⟨1,h⟩
      · exact ⟨-1,h⟩
    · intro s hs
      rcases List.mem_append.mp hs with hx | hy
      · rcases signed_mem hx with rfl | rfl <;> decide
      · rcases signed_mem hy with rfl | rfl <;> decide
  rw [← hf, flatten_sum, normal_eval, coords_elem]

private theorem perm_normal {w : List G} (x y k : ℤ) :
    List.Perm w (normal x y k) ↔ (∀ s ∈ w, s ∈ T) ∧
      sumCoords w = (x,y,k) ∧ w.length = normG (elem x y k) := by
  constructor
  · intro h
    refine ⟨fun s hs => normal_mem x y k s (h.mem_iff.mp hs), ?_, h.length_eq.trans (normal_length x y k)⟩
    exact (h.map coords).sum_eq.trans (sum_normal x y k)
  · rintro ⟨hw, he, hl⟩
    have h := minimal_counts hw he hl
    have hn := minimal_counts (normal_mem x y k) (sum_normal x y k) (normal_length x y k)
    apply List.perm_iff_count.mpr
    intro s
    by_cases hs : s ∈ T
    · rcases (memT s).mp hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h.1.trans hn.1.symm
      · exact h.2.1.trans hn.2.1.symm
      · exact h.2.2.1.trans hn.2.2.1.symm
      · exact h.2.2.2.1.trans hn.2.2.2.1.symm
      · exact h.2.2.2.2.1.trans hn.2.2.2.2.1.symm
      · exact h.2.2.2.2.2.trans hn.2.2.2.2.2.symm
    · rw [List.count_eq_zero_of_not_mem (fun hh => hs (hw s hh)),
        List.count_eq_zero_of_not_mem (fun hh => hs (normal_mem x y k s hh))]

end OMA.S_mo_249206

namespace OMA.S_mo_249206

private theorem flatten_geodesic (x y k : ℤ) (w : List G) :
    w ∈ geodesics T (elem x y k)⁻¹ ↔ List.Perm (flatten w) (normal x y k) := by
  rw [perm_normal, flatten_length, flatten_sum, flatten_mem]
  simp only [geodesics, Set.mem_ofPred_eq, inv_inv, length_T, ← coords_elem x y k,
    coords_inj.eq_iff]

open scoped BigOperators

private theorem count_indices (s : G) (w : List G) :
    (∑ i ∈ Finset.range w.length, if w[i]? = some s then 1 else 0 : ℕ) = w.count s := by
  induction w with
  | nil => simp
  | cons t w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, ih,
      List.count_cons, beq_iff_eq]

/-- Circular rotation makes the count for any position equal to that for the first position. -/
private theorem perm_count_ratio (v : List G) (s : G) :
    let P := v.permutations.toFinset
    v.length * (P.filter (fun w => w.head? = some s)).card = P.card * v.count s := by
  intro P
  have memP (w : List G) : w ∈ P ↔ List.Perm w v := by
    simp [P, List.mem_permutations]
  have pos_count (i : ℕ) (hi : i < v.length) :
      (P.filter (fun w => w[i]? = some s)).card = (P.filter (fun w => w.head? = some s)).card := by
    apply Finset.card_nbij' (fun w => w.rotate i) (fun w => w.rotate (v.length-i))
    · intro w hw
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hw
      have hl := ((memP w).mp hp).length_eq
      exact Finset.mem_filter.mpr ⟨(memP _).mpr ((w.rotate_perm i).trans ((memP w).mp hp)),
        (List.head?_rotate (hl ▸ hi)).trans he⟩
    · intro w hw
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hw
      have hl := ((memP w).mp hp).length_eq
      refine Finset.mem_filter.mpr ⟨(memP _).mpr
        ((w.rotate_perm _).trans ((memP w).mp hp)), ?_⟩
      rw [← List.head?_rotate (by rw [List.length_rotate, hl]; exact hi), List.rotate_rotate]
      rw [show v.length-i+i = w.length by omega, List.rotate_length]
      exact he
    · intro w hw
      have hl := ((memP w).mp (Finset.mem_filter.mp hw).1).length_eq
      dsimp only
      rw [List.rotate_rotate, show i+(v.length-i) = w.length by omega, List.rotate_length]
    · intro w hw
      have hl := ((memP w).mp (Finset.mem_filter.mp hw).1).length_eq
      dsimp only
      rw [List.rotate_rotate, show v.length-i+i = w.length by omega, List.rotate_length]
  calc
    _ = ∑ i ∈ Finset.range v.length, (P.filter (fun w => w[i]? = some s)).card := by
      rw [Finset.sum_congr rfl (fun i hi => pos_count i (Finset.mem_range.mp hi))]
      simp
    _ = ∑ i ∈ Finset.range v.length, ∑ w ∈ P, if w[i]? = some s then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id]
    _ = ∑ w ∈ P, ∑ i ∈ Finset.range v.length, if w[i]? = some s then 1 else 0 :=
      Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_congr rfl (fun w hw => show (∑ i ∈ Finset.range v.length,
        if w[i]? = some s then 1 else 0 : ℕ) = v.count s from by
          have hp := (memP w).mp hw
          rw [← hp.length_eq, count_indices]
          exact hp.count_eq s)]
      simp

private theorem fraction_T (x y k : ℤ) (s : G) (hn : normG (elem x y k) ≠ 0) :
    proportion T (elem x y k)⁻¹ s = ((normal x y k).count s : ℝ) / normG (elem x y k) := by
  let v := normal x y k
  let P := v.permutations.toFinset
  let Q := P.filter (fun w => w.head? = some s)
  have hp (w : List G) : w ∈ P ↔ List.Perm w v := by simp [P, List.mem_permutations]
  have hb (w : List G) : w ∈ geodesics T (elem x y k)⁻¹ ↔ flatten w ∈ P :=
    (flatten_geodesic x y k w).trans (hp _).symm
  have hq (w : List G) :
      w ∈ {w ∈ geodesics T (elem x y k)⁻¹ | w.head? = some s} ↔ flatten w ∈ Q := by
    simp only [Set.mem_ofPred_eq, hb, Q, Finset.mem_filter, flatten_head]
  have transfer (R : Set (List G)) (U : Finset (List G))
      (hh : ∀ w, w ∈ R ↔ flatten w ∈ U) : R.ncard = U.card := by
    have hf : Set.BijOn flatten R (U : Set (List G)) := by
      refine ⟨fun w hw => (hh w).mp hw, ?_, ?_⟩
      · intro u _ w _ h
        simpa [flatten_inv] using congrArg flatten h
      · intro w hw
        refine ⟨flatten w, (hh _).mpr ?_, flatten_inv w⟩
        simpa [flatten_inv] using hw
    rw [hf.ncard_eq, Set.ncard_coe_finset]
  have hpc : 0 < P.card := Finset.card_pos.mpr ⟨v, (hp v).mpr (List.Perm.refl _)⟩
  have he : v.length * Q.card = P.card * v.count s := perm_count_ratio v s
  rw [normal_length] at he
  unfold proportion
  rw [transfer _ Q hq, transfer _ P hb]
  apply (div_eq_div_iff (by exact_mod_cast hpc.ne') (by exact_mod_cast hn)).mpr
  exact_mod_cast (mul_comm Q.card _).trans he |>.trans (mul_comm P.card _)

private noncomputable def multiplicity (s g : G) : ℕ :=
  (normal (coords g).1 (coords g).2.1 (coords g).2.2).count s

private theorem multiplicity_le (s g : G) : multiplicity s g ≤ normG g := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  unfold multiplicity
  rw [coords_elem, ← normal_length]
  exact List.count_le_length

private theorem multiplicity_change (s : G) (hs : s ∈ T) (x y k u v l : ℤ) :
    |(multiplicity s (elem u v l) : ℝ) - multiplicity s (elem x y k)| ≤
      ((u-x).natAbs + (v-y).natAbs + (l-k).natAbs : ℕ) := by
  have H (i j : ℤ) : |(j.toNat : ℝ) - i.toNat| ≤ ((j-i).natAbs : ℕ) := by
    have h₁ : (j.toNat : ℤ) - i.toNat ≤ (j-i).natAbs := by omega
    have h₂ : -((j-i).natAbs : ℤ) ≤ (j.toNat : ℤ) - i.toNat := by omega
    apply abs_le.mpr
    have hu := (Int.cast_le (R := ℝ)).mpr h₁
    have hv := (Int.cast_le (R := ℝ)).mpr h₂
    push_cast only [Int.cast_sub, Int.cast_neg, Int.cast_natCast] at hu hv
    exact ⟨hv,hu⟩
  have H' (i j : ℤ) : |(((-j).toNat : ℕ) : ℝ) - (-i).toNat| ≤ ((j-i).natAbs : ℕ) := by
    rw [← Int.natAbs_neg (j-i), neg_sub, show i-j = -j - -i by ring]
    exact H (-i) (-j)
  have h := minimal_counts (normal_mem x y k) (sum_normal x y k) (normal_length x y k)
  have h' := minimal_counts (normal_mem u v l) (sum_normal u v l) (normal_length u v l)
  rcases (memT s).mp hs with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [multiplicity, coords_elem, h.1, h'.1]
    exact (H x u).trans (by norm_cast; omega)
  · simp only [multiplicity, coords_elem, h.2.1, h'.2.1]
    exact (H' x u).trans (by norm_cast; omega)
  · simp only [multiplicity, coords_elem, h.2.2.1, h'.2.2.1]
    exact (H y v).trans (by norm_cast; omega)
  · simp only [multiplicity, coords_elem, h.2.2.2.1, h'.2.2.2.1]
    exact (H' y v).trans (by norm_cast; omega)
  · simp only [multiplicity, coords_elem, h.2.2.2.2.1, h'.2.2.2.2.1]
    exact (H k l).trans (by norm_cast; omega)
  · simp only [multiplicity, coords_elem, h.2.2.2.2.2, h'.2.2.2.2.2]
    exact (H' k l).trans (by norm_cast; omega)

private theorem norm_nonzero {g : G} (h : g ≠ 1) : normG g ≠ 0 := by
  obtain ⟨x,y,k,rfl⟩ := elem_surj g
  rw [norm_elem]
  intro hz
  have hx : x = 0 := by omega
  have hy : y = 0 := by omega
  have hk : k = 0 := by omega
  exact h (by subst x y k; rfl)

private theorem proportion_formula (g s : G) (hg : g ≠ 1) :
    proportion T g s = (multiplicity s g⁻¹ : ℝ) / normG g⁻¹ := by
  obtain ⟨x,y,k,h⟩ := elem_surj g⁻¹
  have hi : (elem x y k)⁻¹ = g := by simp [h]
  have hn := norm_nonzero (show g⁻¹ ≠ 1 by simpa using hg)
  rw [← h] at hn
  simpa only [hi, ← h, multiplicity, coords_elem] using fraction_T x y k s hn

private theorem ratio_bound (a' a d' d L : ℝ) (hd : 0 < d) (hd' : 0 < d')
    (ha' : 0 ≤ a') (had' : a' ≤ d') (ha : |a'-a| ≤ L) (hle : |d-d'| ≤ L) :
    |a'/d'-a/d| ≤ (2*L)/d := by
  have hr : 0 ≤ a'/d' := div_nonneg ha' hd'.le
  have hp : a'/d' ≤ 1 := (div_le_one hd').mpr had'
  have he : a'/d'-a/d = ((a'-a)+(a'/d')*(d-d'))/d := by
    field_simp
    ring
  rw [he, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    _ ≤ |a'-a| + (a'/d') * |d-d'| := by simpa [abs_mul, abs_of_nonneg hr] using abs_add_le (a'-a) ((a'/d')*(d-d'))
    _ ≤ L + 1 * L := add_le_add ha (mul_le_mul hp hle (abs_nonneg _) zero_le_one)
    _ = 2*L := by ring

private theorem good_T : InClassC T := by
  intro g
  refine ⟨2*(normG g : ℝ)+1, by positivity, ?_⟩
  intro s hs h hh hgh
  have hgh' : g*h ≠ 1 := by
    intro he
    apply hgh
    calc
      h = g⁻¹ * (g*h) := (inv_mul_cancel_left g h).symm
      _ = g⁻¹ := by rw [he, mul_one]
  rw [proportion_formula _ _ hh, proportion_formula _ _ hgh', length_T, ← norm_inv h]
  have hnorm : normG (g*h)⁻¹ = normG (h⁻¹ * g⁻¹) := by rw [mul_inv_rev]
  have h₁ := norm_mul h⁻¹ g⁻¹
  have h₂ := norm_mul (g*h)⁻¹ g
  rw [← hnorm, norm_inv g] at h₁
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, ← hnorm] at h₂
  have hd : |(normG h⁻¹ : ℝ) - normG (g*h)⁻¹| ≤ normG g := by
    have hu : (normG (g*h)⁻¹ : ℝ) ≤ (normG h⁻¹ : ℝ) + normG g := by exact_mod_cast h₁
    have hv : (normG h⁻¹ : ℝ) ≤ (normG (g*h)⁻¹ : ℝ) + normG g := by exact_mod_cast h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha : |(multiplicity s (g*h)⁻¹ : ℝ) - multiplicity s h⁻¹| ≤ normG g := by
    obtain ⟨x,y,k,hx⟩ := elem_surj h⁻¹
    obtain ⟨u,v,l,hu⟩ := elem_surj (g*h)⁻¹
    rw [← hx, ← hu]
    have he : normG ((elem x y k)⁻¹ * elem u v l) = normG g := by
      rw [hx, hu, inv_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, norm_inv]
    rw [norm_distance] at he
    exact (multiplicity_change s hs x y k u v l).trans (by rw [he])
  have hpos : (0 : ℝ) < normG h⁻¹ := by
    exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero (show h⁻¹ ≠ 1 by simpa using hh))
  have hpos' : (0 : ℝ) < normG (g*h)⁻¹ := by
    have hn : (g*h)⁻¹ ≠ 1 := by
      intro he
      apply hgh'
      simpa only [inv_inv, inv_one] using congrArg Inv.inv he
    exact_mod_cast Nat.pos_of_ne_zero (norm_nonzero hn)
  have hbound := ratio_bound _ _ _ _ _ hpos hpos' (by positivity)
    (by exact_mod_cast multiplicity_le s (g*h)⁻¹) ha hd
  exact hbound.trans (div_le_div_of_nonneg_right (by linarith) hpos.le)

private theorem result :
    ∃ (H : Type) (_ : Group H), ∃ S T : Finset H, IsMarking S ∧ IsMarking T ∧
      Automatic (G := H) ∧ PolynomialGrowth S ∧ ¬ InClassC S ∧ InClassC T :=
  ⟨G, inferInstance, S, T, marking_S, marking_T, automatic_G, growth_G, bad_S, good_T⟩

end OMA.S_mo_249206

theorem OMA.solution : type_of% @OMA.S_mo_249206.main :=
  OMA.S_mo_249206.result
