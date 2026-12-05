import OMAStatements.S_oeis_a193020

namespace A193Proof

/-- Write each gap using the padding digit, followed by one marker digit.
The final argument gives the length of the trailing padding. -/
def gw (d b : ℕ) : List ℕ → ℕ → List ℕ
  | [], t => List.replicate t d
  | x :: xs, t => List.replicate x d ++ b :: gw d b xs t

end A193Proof

open OMA.S_oeis_a193020

namespace A193Proof

lemma shuffle_perm (l r w : List ℕ) (h : w ∈ shuffles l r) :
    w.Perm (l ++ r) := by
  induction l, r using shuffles.induct generalizing w with
  | case1 ys =>
    obtain rfl : w = ys := by simpa [shuffles] using h
    exact List.Perm.refl _
  | case2 a as =>
    obtain rfl : w = a :: as := by simpa [shuffles] using h
    simpa using List.Perm.refl (a :: as)
  | case3 a as b bs hl hr =>
    rw [shuffles] at h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact (hl v hv).cons a
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact ((hr v hv).cons b).trans (List.perm_middle.symm)

lemma gw_mem {d b : ℕ} (gs : List ℕ) (t z : ℕ) (h : z ∈ gw d b gs t) :
    z = d ∨ z = b := by
  induction gs with
  | nil => simp [gw] at h; aesop
  | cons x xs ih =>
    simp [gw] at h
    aesop

lemma gw_count {d b : ℕ} (hd : d ≠ b) (gs : List ℕ) (t : ℕ) :
    (gw d b gs t).count b = gs.length := by
  induction gs with
  | nil => simp [gw, List.count_replicate, hd]
  | cons x xs ih => simp [gw, List.count_replicate, hd, ih]

lemma gaps_of_word {d b : ℕ} (hd : d ≠ b) (w : List ℕ)
    (hw : ∀ z ∈ w, z = d ∨ z = b) :
    ∃ gs t, w = gw d b gs t ∧ gs.length = w.count b := by
  induction w with
  | nil => exact ⟨[], 0, rfl, rfl⟩
  | cons z zs ih =>
    obtain ⟨gs,t,ht,hc⟩ := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu))
    rcases hw z List.mem_cons_self with rfl | rfl
    · cases gs with
      | nil =>
        refine ⟨[], t+1, ?_, ?_⟩
        · simp [gw, ht, List.replicate_succ]
        · simpa [hd, Ne.symm hd] using hc
      | cons x xs =>
        refine ⟨(x+1)::xs, t, ?_, ?_⟩
        · simp [gw, ht, List.replicate_succ]
        · simpa [hd, Ne.symm hd] using hc
    · exact ⟨0 :: gs, t, by simp [gw, ht], by simp [hc]⟩

lemma shuffle_gaps {d b : ℕ} (hd : d ≠ b) (l r : List ℕ) (u v : ℕ)
    {w : List ℕ} (h : w ∈ shuffles (gw d b l u) (gw d b r v)) :
    ∃ gs t, w = gw d b gs t ∧ gs.length = l.length + r.length := by
  have hp := shuffle_perm _ _ _ h
  obtain ⟨gs,t,hw,hc⟩ := gaps_of_word hd w (by
    intro z hz
    rcases List.mem_append.mp (hp.mem_iff.mp hz) with hl | hr
    · exact gw_mem _ _ _ hl
    · exact gw_mem _ _ _ hr)
  exact ⟨gs, t, hw, by simp [hc, hp.count_eq b, gw_count hd]⟩

lemma shape2 (l : List ℕ) (h : l.length = 2) : ∃ g g1, l = [g,g1] := by
  cases l with
  | nil => simp_all
  | cons g l =>
    cases l with
    | nil => simp_all
    | cons g1 l =>
      cases l <;> simp_all

lemma shape4 (l : List ℕ) (h : l.length = 4) : ∃ g g1 g2 g3, l = [g,g1,g2,g3] := by
  cases l with
  | nil => simp_all
  | cons g l =>
    cases l with
    | nil => simp_all
    | cons g1 l =>
      cases l with
      | nil => simp_all
      | cons g2 l =>
        cases l with
        | nil => simp_all
        | cons g3 l =>
          cases l <;> simp_all

lemma shape6 (l : List ℕ) (h : l.length = 6) : ∃ g g1 g2 g3 g4 g5, l = [g,g1,g2,g3,g4,g5] := by
  cases l with
  | nil => simp_all
  | cons g l =>
    cases l with
    | nil => simp_all
    | cons g1 l =>
      cases l with
      | nil => simp_all
      | cons g2 l =>
        cases l with
        | nil => simp_all
        | cons g3 l =>
          cases l with
          | nil => simp_all
          | cons g4 l =>
            cases l with
            | nil => simp_all
            | cons g5 l =>
              cases l <;> simp_all

end A193Proof

namespace A193Proof

open OMA.S_oeis_a193020

theorem bridge_right_nil (X : List ℕ) : shuffles X [] = {X} := by
  cases X <;> rw [shuffles]

theorem bridge_cons {c : ℕ} {s X Y : List ℕ} :
    c :: s ∈ shuffles X Y ↔
      (∃ X', X = c :: X' ∧ s ∈ shuffles X' Y) ∨
      (∃ Y', Y = c :: Y' ∧ s ∈ shuffles X Y') := by
  cases X <;> cases Y <;> simp [shuffles, bridge_right_nil, eq_comm, and_comm]

theorem bridge_nil {X Y : List ℕ} :
    [] ∈ shuffles X Y ↔ X = [] ∧ Y = [] := by
  cases X <;> cases Y <;> simp [shuffles]

theorem bridge_rep {d : ℕ} (z : ℕ) (S X Y : List ℕ) :
    List.replicate z d ++ S ∈ shuffles X Y ↔
      ∃ i j U V, i+j=z ∧ X=List.replicate i d ++ U ∧
        Y=List.replicate j d ++ V ∧ S ∈ shuffles U V := by
  induction z generalizing X Y with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, Nat.add_eq_zero_iff]
    constructor
    · intro h
      exact ⟨0,0,X,Y,⟨rfl,rfl⟩,rfl,rfl,h⟩
    · rintro ⟨i,j,U,V,⟨rfl,rfl⟩,rfl,rfl,h⟩
      exact h
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append, bridge_cons]
    constructor
    · rintro (⟨X',rfl,h⟩ | ⟨Y',rfl,h⟩)
      · obtain ⟨i,j,U,V,hz,rfl,rfl,hTail⟩ := (ih _ _).mp h
        exact ⟨i+1,j,U,V,by omega,by simp [List.replicate_succ],rfl,hTail⟩
      · obtain ⟨i,j,U,V,hz,rfl,rfl,hTail⟩ := (ih _ _).mp h
        exact ⟨i,j+1,U,V,by omega,rfl,by simp [List.replicate_succ],hTail⟩
    · rintro ⟨i,j,U,V,hz,rfl,rfl,h⟩
      cases i with
      | zero =>
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
        right
        exact ⟨_,by simp [List.replicate_succ], (ih _ _).mpr
          ⟨0,j,U,V,by omega,rfl,rfl,h⟩⟩
      | succ i =>
        left
        exact ⟨_,by simp [List.replicate_succ], (ih _ _).mpr
          ⟨i,j,U,V,by omega,rfl,rfl,h⟩⟩

theorem bridge_cut {d : ℕ} {X : List ℕ} (hx : ∀ p, X ≠ d :: p) (x i : ℕ) (U : List ℕ) :
    List.replicate x d ++ X = List.replicate i d ++ U ↔
      i ≤ x ∧ U = List.replicate (x-i) d ++ X := by
  induction x generalizing i with
  | zero =>
    cases i with
    | zero => simp [eq_comm]
    | succ i => simp [List.replicate_succ, hx]
  | succ x ih =>
    cases i with
    | zero => simp [eq_comm]
    | succ i => simpa [List.replicate_succ] using ih i

theorem bridge_hit {d b : ℕ} (hd : d ≠ b) {X : List ℕ} (hx : ∀ p, X ≠ d :: p)
    (x i : ℕ) (U : List ℕ) :
    List.replicate x d ++ X = List.replicate i d ++ b :: U ↔ x = i ∧ X = b :: U := by
  induction x generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [List.replicate_succ,hx]
  | succ x ih =>
    cases i with
    | zero => simp [List.replicate_succ,hd]
    | succ i => simpa [List.replicate_succ] using ih i

theorem bridge_step {d b : ℕ} (hd : d ≠ b) (z x y : ℕ) (S X Y : List ℕ)
    (hx : ∀ p, X ≠ d :: p) (hy : ∀ p, Y ≠ d :: p) :
    List.replicate z d ++ b :: S ∈
      shuffles (List.replicate x d ++ X) (List.replicate y d ++ Y) ↔
    (∃ U, X=b::U ∧ x ≤ z ∧ z-x ≤ y ∧ S ∈ shuffles U (List.replicate (y-(z-x)) d ++ Y)) ∨
    (∃ V, Y=b::V ∧ y ≤ z ∧ z-y ≤ x ∧ S ∈ shuffles (List.replicate (x-(z-y)) d ++ X) V) := by
  rw [bridge_rep]
  constructor
  · rintro ⟨i,j,U,V,hs,hX,hY,hmem⟩
    rcases bridge_cons.mp hmem with ⟨T,rfl,ht⟩ | ⟨T,rfl,ht⟩
    · obtain ⟨rfl,hT⟩ := (bridge_hit hd hx _ _ _).mp hX
      obtain ⟨hj,rfl⟩ := (bridge_cut hy _ _ _).mp hY
      have h : z-x=j := by omega
      exact Or.inl ⟨T,hT,by omega,by omega,by simpa [h] using ht⟩
    · obtain ⟨rfl,hT⟩ := (bridge_hit hd hy _ _ _).mp hY
      obtain ⟨hi,rfl⟩ := (bridge_cut hx _ _ _).mp hX
      have h : z-y=i := by omega
      exact Or.inr ⟨T,hT,by omega,by omega,by simpa [h] using ht⟩
  · rintro (⟨T,rfl,hx,hy,ht⟩ | ⟨T,rfl,hy,hx,ht⟩)
    · refine ⟨x,z-x,b::T,_,by omega,rfl, (bridge_cut ‹∀ p, Y ≠ d :: p› _ _ _).mpr
          ⟨hy,rfl⟩,bridge_cons.mpr (Or.inl ⟨T,rfl,ht⟩)⟩
    · refine ⟨z-y,y,_,b::T,by omega,(bridge_cut ‹∀ p, X ≠ d :: p› _ _ _).mpr
          ⟨hx,rfl⟩,rfl,bridge_cons.mpr (Or.inr ⟨T,rfl,ht⟩)⟩

theorem gw_mem_nn {d b z t u v : ℕ} {zs : List ℕ} (hd : d ≠ b) :
    gw d b (z::zs) t ∈ shuffles (gw d b [] u) (gw d b [] v) ↔ False := by
  simpa [gw] using bridge_step hd z u v (gw d b zs t) [] [] (by simp) (by simp)

theorem gw_mem_cn {d b z x t u v : ℕ} {zs xs : List ℕ} (hd : d ≠ b) :
    gw d b (z::zs) t ∈ shuffles (gw d b (x::xs) u) (gw d b [] v) ↔
    x ≤ z ∧ z-x ≤ v ∧ gw d b zs t ∈ shuffles (gw d b xs u) (gw d b [] (v-(z-x))) := by
  simpa [gw] using bridge_step hd z x v (gw d b zs t) (b::gw d b xs u) []
    (by simp [Ne.symm hd]) (by simp)

theorem gw_mem_nc {d b z y t u v : ℕ} {zs ys : List ℕ} (hd : d ≠ b) :
    gw d b (z::zs) t ∈ shuffles (gw d b [] u) (gw d b (y::ys) v) ↔
    y ≤ z ∧ z-y ≤ u ∧ gw d b zs t ∈ shuffles (gw d b [] (u-(z-y))) (gw d b ys v) := by
  simpa [gw] using bridge_step hd z u y (gw d b zs t) [] (b::gw d b ys v)
    (by simp) (by simp [Ne.symm hd])

theorem gw_mem_cc {d b z x y t u v : ℕ} {zs xs ys : List ℕ} (hd : d ≠ b) :
    gw d b (z::zs) t ∈ shuffles (gw d b (x::xs) u) (gw d b (y::ys) v) ↔
    (x ≤ z ∧ z-x ≤ y ∧ gw d b zs t ∈
      shuffles (gw d b xs u) (gw d b ((y-(z-x))::ys) v)) ∨
    (y ≤ z ∧ z-y ≤ x ∧ gw d b zs t ∈
      shuffles (gw d b ((x-(z-y))::xs) u) (gw d b ys v)) := by
  simpa [gw] using bridge_step hd z x y (gw d b zs t) (b::gw d b xs u) (b::gw d b ys v)
    (by simp [Ne.symm hd]) (by simp [Ne.symm hd])

theorem gw_eq_pure {d b u i : ℕ} (hd : d ≠ b) (xs : List ℕ) :
    gw d b xs u = List.replicate i d ↔ xs = [] ∧ u=i := by
  cases xs with
  | nil =>
    simp only [gw, true_and]
    constructor
    · intro h
      simpa using congrArg List.length h
    · rintro rfl
      rfl
  | cons x xs =>
    simp only [List.cons_ne_nil, false_and, iff_false]
    intro h
    have hb : b ∈ gw d b (x::xs) u := by simp [gw]
    rw [h] at hb
    simpa [List.mem_replicate, Ne.symm hd] using hb

theorem gw_mem_out_nil {d b t u v : ℕ} {xs ys : List ℕ} (hd : d ≠ b) :
    gw d b [] t ∈ shuffles (gw d b xs u) (gw d b ys v) ↔
      xs=[] ∧ ys=[] ∧ t=u+v := by
  have H := bridge_rep (d := d) t [] (gw d b xs u) (gw d b ys v)
  simp only [List.append_nil, bridge_nil] at H
  change List.replicate t d ∈ _ ↔ _
  rw [H]
  constructor
  · rintro ⟨i,j,U,V,hs,hx,hy,rfl,rfl⟩
    simp only [List.append_nil] at hx hy
    obtain ⟨rfl,rfl⟩ := (gw_eq_pure hd xs).mp hx
    obtain ⟨rfl,rfl⟩ := (gw_eq_pure hd ys).mp hy
    exact ⟨rfl,rfl,hs.symm⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨u,v,[],[],rfl,by simp [gw],by simp [gw],rfl,rfl⟩

end A193Proof

namespace A193Proof

def readGaps (b : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], i => ([], i)
  | x :: xs, i =>
      if x = b then
        let r := readGaps b xs 0
        (i :: r.1, r.2)
      else readGaps b xs (i + 1)

theorem readGaps_pad {d b : ℕ} (h : d ≠ b) (n : ℕ) (w : List ℕ) (i : ℕ) :
    readGaps b (List.replicate n d ++ w) i = readGaps b w (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
      simp [List.replicate_succ, readGaps, h, ih, Nat.add_comm,
        Nat.add_left_comm]

theorem readGaps_gw {d b : ℕ} (h : d ≠ b) (gs : List ℕ) (t : ℕ) :
    readGaps b (gw d b gs t) 0 = (gs, t) := by
  induction gs with
  | nil =>
      simpa [gw, readGaps] using readGaps_pad h t [] 0
  | cons g gs ih => simp [gw, readGaps_pad h, readGaps, ih]

theorem gw_inj {d b : ℕ} (h : d ≠ b) {gs hs : List ℕ} {s t : ℕ}
    (he : gw d b gs s = gw d b hs t) : gs = hs ∧ s = t := by
  have hh := congrArg (fun w => readGaps b w 0) he
  simpa [readGaps_gw h] using hh

def weakPairs (m : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (m + 1)).sigma fun v => Finset.range (v + 1)

theorem mem_weakPairs {u v m : ℕ} :
    (⟨v,u⟩ : Σ _ : ℕ, ℕ) ∈ weakPairs m ↔ u ≤ v ∧ v ≤ m := by
  simp [weakPairs, and_comm]

theorem card_weakPairs (m : ℕ) :
    (weakPairs m).card = (m+1)*(m+2)/2 := by
  simp only [weakPairs, Finset.card_sigma, Finset.card_range]
  have hh := Finset.sum_range_id_mul_two (m+1)
  simp only [Nat.add_sub_cancel] at hh
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  apply Nat.eq_div_of_mul_eq_right (by decide)
  nlinarith

def singleOutputs (d b p q : ℕ) : Finset (List ℕ) :=
  ((Finset.range (p+1)).product (Finset.range (q+1))).image fun z =>
    gw d b [p+z.1, p-z.1+(q-z.2)] (q+z.2)

def doubleOutputs (d b p : ℕ) : Finset (List ℕ) :=
  (weakPairs p).image fun z => gw d b [p+z.2,z.1-z.2,p-z.1,0] 0

def middleOutputs (d b m t : ℕ) : Finset (List ℕ) :=
  ((Finset.range (m+1)).product
    ((Finset.range (m+1)).product (Finset.range (t+1)))).image fun z =>
      gw d b [0,z.1,m+z.2.1-z.1,m+z.2.2-z.2.1] (2*t-z.2.2)

def tripleOutputs (d b m : ℕ) : Finset (List ℕ) :=
  ((Finset.range (m+1)).product (weakPairs m)).image fun z =>
    gw d b [0,z.1,m+z.2.2-z.1,z.2.1-z.2.2,m-z.2.1,0] 0

theorem rangePairBounds {x y p q : ℕ}
    (h : (x,y) ∈ (Finset.range (p+1)).product (Finset.range (q+1))) : x ≤ p ∧ y ≤ q :=
  ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp h).1),
   Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp h).2)⟩

theorem rangeTripleBounds {x y j m t : ℕ} (h : (x,y,j) ∈
    (Finset.range (m+1)).product ((Finset.range (m+1)).product (Finset.range (t+1)))) :
    x ≤ m ∧ y ≤ m ∧ j ≤ t :=
  ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp h).1),
   rangePairBounds (Finset.mem_product.mp h).2⟩

theorem rangeWeakBounds {x v u m : ℕ}
    (h : (x,(⟨v,u⟩ : Σ _ : ℕ, ℕ)) ∈ (Finset.range (m+1)).product (weakPairs m)) :
    x ≤ m ∧ u ≤ v ∧ v ≤ m :=
  ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp h).1),
   mem_weakPairs.mp (Finset.mem_product.mp h).2⟩

theorem mem_singleOutputs {d b p q : ℕ} {w : List ℕ} :
    w ∈ singleOutputs d b p q ↔
      ∃ x y, x ≤ p ∧ y ≤ q ∧ w = gw d b [p+x,p-x+(q-y)] (q+y) := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩, hm, rfl⟩ := Finset.mem_image.mp h
    replace hm := rangePairBounds hm
    exact ⟨x, y, hm.1, hm.2, rfl⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact Finset.mem_image.mpr ⟨(x,y), by simpa using And.intro hx hy, rfl⟩

theorem mem_doubleOutputs {d b p : ℕ} {w : List ℕ} :
    w ∈ doubleOutputs d b p ↔
      ∃ u v, u ≤ v ∧ v ≤ p ∧ w = gw d b [p+u,v-u,p-v,0] 0 := by
  constructor
  · intro h
    obtain ⟨⟨v,u⟩, hm, rfl⟩ := Finset.mem_image.mp h
    exact ⟨u, v, (mem_weakPairs.mp hm).1, (mem_weakPairs.mp hm).2, rfl⟩
  · rintro ⟨u,v,hu,hv,rfl⟩
    exact Finset.mem_image.mpr ⟨⟨v,u⟩, mem_weakPairs.mpr ⟨hu,hv⟩, rfl⟩

theorem mem_middleOutputs {d b m t : ℕ} {w : List ℕ} :
    w ∈ middleOutputs d b m t ↔
      ∃ x y j, x ≤ m ∧ y ≤ m ∧ j ≤ t ∧ w = gw d b [0,x,m+y-x,m+j-y] (2*t-j) := by
  constructor
  · intro h
    obtain ⟨⟨x,y,j⟩, hm, rfl⟩ := Finset.mem_image.mp h
    replace hm := rangeTripleBounds hm
    exact ⟨x,y,j,hm.1,hm.2.1,hm.2.2,rfl⟩
  · rintro ⟨x,y,j,hx,hy,hj,rfl⟩
    exact Finset.mem_image.mpr ⟨(x,y,j), by simpa using And.intro hx (And.intro hy hj), rfl⟩

theorem mem_tripleOutputs {d b m : ℕ} {w : List ℕ} :
    w ∈ tripleOutputs d b m ↔
      ∃ x u v, x ≤ m ∧ u ≤ v ∧ v ≤ m ∧ w = gw d b [0,x,m+u-x,v-u,m-v,0] 0 := by
  constructor
  · intro h
    obtain ⟨⟨x,⟨v,u⟩⟩, hm, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hx,hu,hv⟩ := (Finset.mem_product.mp hm).imp_right mem_weakPairs.mp
    exact ⟨x,u,v,by simpa using hx,hu,hv,rfl⟩
  · rintro ⟨x,u,v,hx,hu,hv,rfl⟩
    exact Finset.mem_image.mpr ⟨(x,⟨v,u⟩),
      Finset.mem_product.mpr ⟨by simpa using hx, mem_weakPairs.mpr ⟨hu,hv⟩⟩, rfl⟩

theorem card_singleOutputs {d b : ℕ} (p q : ℕ) (h : d ≠ b) :
    (singleOutputs d b p q).card = (p+1)*(q+1) := by
  unfold singleOutputs
  rw [Finset.card_image_of_injOn]
  · simp
  · rintro ⟨x,y⟩ _ ⟨x',y'⟩ _ he
    obtain ⟨hg,ht⟩ := gw_inj h he
    simp only [List.cons.injEq] at hg
    congr 1 <;> omega

theorem card_doubleOutputs {d b : ℕ} (p : ℕ) (h : d ≠ b) :
    (doubleOutputs d b p).card = (p+1)*(p+2)/2 := by
  unfold doubleOutputs
  rw [Finset.card_image_of_injOn]
  · exact card_weakPairs p
  · rintro ⟨v,u⟩ h1 ⟨v',u'⟩ h2 he
    obtain ⟨hg,_⟩ := gw_inj h he
    simp only [List.cons.injEq] at hg
    obtain ⟨_, hv⟩ := mem_weakPairs.mp h1
    obtain ⟨_, hv'⟩ := mem_weakPairs.mp h2
    obtain rfl : v = v' := by omega
    obtain rfl : u = u' := by omega
    rfl

theorem card_middleOutputs {d b : ℕ} (m t : ℕ) (h : d ≠ b) :
    (middleOutputs d b m t).card = (m+1)*(m+1)*(t+1) := by
  unfold middleOutputs
  rw [Finset.card_image_of_injOn]
  · simp [Nat.mul_assoc]
  · rintro ⟨x,y,j⟩ h1 ⟨x',y',j'⟩ h2 he
    obtain ⟨hg,ht⟩ := gw_inj h he
    simp only [List.cons.injEq] at hg
    replace h1 := rangeTripleBounds h1
    replace h2 := rangeTripleBounds h2
    dsimp at ht
    obtain rfl : x = x' := by omega
    obtain rfl : y = y' := by omega
    obtain rfl : j = j' := by omega
    rfl

theorem card_tripleOutputs {d b : ℕ} (m : ℕ) (h : d ≠ b) :
    (tripleOutputs d b m).card = (m+1)*((m+1)*(m+2)/2) := by
  unfold tripleOutputs
  rw [Finset.card_image_of_injOn]
  · simp [card_weakPairs]
  · rintro ⟨x,⟨v,u⟩⟩ h1 ⟨x',⟨v',u'⟩⟩ h2 he
    obtain ⟨hg,_⟩ := gw_inj h he
    simp only [List.cons.injEq] at hg
    replace h1 := rangeWeakBounds h1
    replace h2 := rangeWeakBounds h2
    obtain rfl : x = x' := by omega
    obtain rfl : v = v' := by omega
    obtain rfl : u = u' := by omega
    rfl

end A193Proof

namespace A193Proof

open OMA.S_oeis_a193020

theorem appendBinaryDigit {x d : ℕ} (hx : 0 < x) (hd : d < 2) :
    binaryWord (d + 2 * x) = binaryWord x ++ [d] := by
  have hx' : x ≠ 0 := by omega
  have hx'' : d + 2 * x ≠ 0 := by omega
  simp only [binaryWord, if_neg hx', if_neg hx'',
    Nat.digits_add 2 (by decide) d x hd (Or.inr hx'), List.reverse_cons]

theorem binaryPower (n : ℕ) : binaryWord (2 ^ n) = 1 :: List.replicate n 0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ', ← Nat.zero_add (2 * 2 ^ n),
      appendBinaryDigit (by positivity) (by decide), ih, List.replicate_add]
    rfl

theorem binaryOnes (n : ℕ) :
    binaryWord (2 ^ (n + 1) - 1) = List.replicate (n + 1) 1 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have hp : 0 < (2 : ℕ) ^ n := by positivity
    have hx : 0 < (2 : ℕ) ^ (n + 1) - 1 := by rw [pow_succ]; omega
    have he : 2 ^ (n + 1 + 1) - 1 = 1 + 2 * (2 ^ (n + 1) - 1) := by
      rw [pow_succ]; omega
    rw [he, appendBinaryDigit hx (by decide), ih, List.replicate_add (n + 1) 1]
    rfl

theorem digitsMinusFive (n : ℕ) : binaryWord (2 ^ (n + 4) - 5) =
    gw 1 0 [n + 1] 2 := by
  have h : 0 < (2 : ℕ) ^ n := by positivity
  have hx : 0 < (2 : ℕ) ^ (n + 1) - 1 := by rw [pow_succ]; omega
  have he : 2 ^ (n + 4) - 5 = 1 + 2 * (1 + 2 * (0 + 2 * (2 ^ (n + 1) - 1))) := by
    simp only [pow_succ]; omega
  rw [he, appendBinaryDigit (by omega) (by decide),
    appendBinaryDigit (by omega) (by decide), appendBinaryDigit hx (by decide), binaryOnes]
  simp [gw, List.append_assoc]

theorem digitsMinusFour (n : ℕ) : binaryWord (2 ^ (n + 4) - 4) =
    gw 1 0 [n + 2, 0] 0 := by
  have h : 0 < (2 : ℕ) ^ n := by positivity
  have hx : 0 < (2 : ℕ) ^ (n + 2) - 1 := by simp only [pow_succ]; omega
  have he : 2 ^ (n + 4) - 4 = 0 + 2 * (0 + 2 * (2 ^ (n + 2) - 1)) := by
    simp only [pow_succ]; omega
  rw [he, appendBinaryDigit (by omega) (by decide), appendBinaryDigit hx (by decide),
    binaryOnes (n + 1)]
  simp [gw, List.append_assoc]

theorem digitsMinusThree (n : ℕ) : binaryWord (2 ^ (n + 4) - 3) =
    gw 1 0 [n + 2] 1 := by
  have h : 0 < (2 : ℕ) ^ n := by positivity
  have hx : 0 < (2 : ℕ) ^ (n + 2) - 1 := by simp only [pow_succ]; omega
  have he : 2 ^ (n + 4) - 3 = 1 + 2 * (0 + 2 * (2 ^ (n + 2) - 1)) := by
    simp only [pow_succ]; omega
  rw [he, appendBinaryDigit (by omega) (by decide), appendBinaryDigit hx (by decide),
    binaryOnes (n + 1)]
  simp [gw, List.append_assoc]

theorem digitsMinusTwo (n : ℕ) : binaryWord (2 ^ (n + 4) - 2) =
    gw 1 0 [n + 3] 0 := by
  have h : 0 < (2 : ℕ) ^ n := by positivity
  have hx : 0 < (2 : ℕ) ^ (n + 3) - 1 := by simp only [pow_succ]; omega
  have he : 2 ^ (n + 4) - 2 = 0 + 2 * (2 ^ (n + 3) - 1) := by
    simp only [pow_succ]; omega
  rw [he, appendBinaryDigit hx (by decide), binaryOnes (n + 2)]
  rfl

theorem digitsMinusOne (n : ℕ) : binaryWord (2 ^ (n + 4) - 1) =
    gw 1 0 [] (n + 4) := binaryOnes (n + 3)

theorem digitsPower (n : ℕ) : binaryWord (2 ^ (n + 4)) =
    gw 0 1 [0] (n + 4) := binaryPower (n + 4)

theorem digitsPlusOne (n : ℕ) : binaryWord (2 ^ (n + 4) + 1) =
    gw 0 1 [0, n + 3] 0 := by
  have he : 2 ^ (n + 4) + 1 = 1 + 2 * 2 ^ (n + 3) := by
    rw [show n + 4 = (n + 3) + 1 from rfl, pow_succ']; omega
  rw [he, appendBinaryDigit (by positivity) (by decide), binaryPower]
  rfl

theorem digitsPlusTwo (n : ℕ) : binaryWord (2 ^ (n + 4) + 2) =
    gw 0 1 [0, n + 2] 1 := by
  have he : 2 ^ (n + 4) + 2 = 0 + 2 * (1 + 2 * 2 ^ (n + 2)) := by
    simp only [pow_succ]; omega
  rw [he, appendBinaryDigit (by positivity) (by decide),
    appendBinaryDigit (by positivity) (by decide), binaryPower]
  simp [gw, List.append_assoc]

theorem digitsPlusThree (n : ℕ) : binaryWord (2 ^ (n + 4) + 3) =
    gw 0 1 [0, n + 2, 0] 0 := by
  have he : 2 ^ (n + 4) + 3 = 1 + 2 * (1 + 2 * 2 ^ (n + 2)) := by
    simp only [pow_succ]; omega
  rw [he, appendBinaryDigit (by positivity) (by decide),
    appendBinaryDigit (by positivity) (by decide), binaryPower]
  simp [gw, List.append_assoc]

end A193Proof

namespace A193Proof

open OMA.S_oeis_a193020

theorem constantCard (d b n : ℕ) :
    (shuffles (gw d b [] n) (gw d b [] n)).card = 1 := by
  have hd : d ≠ d + 1 := by omega
  change (shuffles (gw d (d + 1) [] n) (gw d (d + 1) [] n)).card = 1
  apply Finset.card_eq_one.mpr
  refine ⟨gw d (d + 1) [] (n + n), ?_⟩
  ext w
  simp only [Finset.mem_singleton]
  constructor
  · intro hw
    obtain ⟨gs,t,rfl,hg⟩ := shuffle_gaps hd [] [] n n hw
    obtain rfl : gs = [] := List.length_eq_zero_iff.mp hg
    obtain ⟨_,_,rfl⟩ := (gw_mem_out_nil hd).mp hw
    rfl
  · rintro rfl
    exact (gw_mem_out_nil hd).mpr ⟨rfl,rfl,rfl⟩

theorem singleSupport {d b : ℕ} (hd : d ≠ b) (p q : ℕ) :
    shuffles (gw d b [p] q) (gw d b [p] q) = singleOutputs d b p q := by
  ext w
  rw [mem_singleOutputs]
  constructor
  · intro hw
    obtain ⟨gs,t,rfl,hg⟩ := shuffle_gaps hd [p] [p] q q hw
    obtain ⟨x,y,rfl⟩ := shape2 gs hg
    simp only [gw_mem_cc hd, gw_mem_nc hd, gw_mem_cn hd, gw_mem_out_nil hd, true_and] at hw
    refine ⟨x-p,t-q,by omega,by omega,congrArg₂ (gw d b) ?_ (by omega)⟩
    simp only [List.cons.injEq, eq_self, and_true]
    omega
  · rintro ⟨x,y,hx,hy,rfl⟩
    simp only [gw_mem_cc hd, gw_mem_nc hd, gw_mem_cn hd, gw_mem_out_nil hd, true_and]
    left
    omega

theorem doubleSupport {d b : ℕ} (hd : d ≠ b) (p : ℕ) :
    shuffles (gw d b [p,0] 0) (gw d b [p,0] 0) = doubleOutputs d b p := by
  ext w
  rw [mem_doubleOutputs]
  constructor
  · intro hw
    obtain ⟨gs,t,rfl,hg⟩ := shuffle_gaps hd [p,0] [p,0] 0 0 hw
    obtain ⟨a,b',c,e,rfl⟩ := shape4 gs hg
    simp only [gw_mem_cc hd, gw_mem_nc hd, gw_mem_cn hd, gw_mem_out_nil hd,
      true_and, Nat.zero_sub, Nat.sub_zero, Nat.add_zero,
      Nat.zero_le, Nat.le_zero] at hw
    refine ⟨a-p,a+b'-p,by omega,by omega,congrArg₂ (gw d b) ?_ (by omega)⟩
    simp only [List.cons.injEq, eq_self, and_true]
    omega
  · rintro ⟨u,v,hu,hv,rfl⟩
    simp only [gw_mem_cc hd, gw_mem_nc hd, gw_mem_cn hd, gw_mem_out_nil hd,
      true_and, Nat.zero_sub, Nat.sub_zero, Nat.add_zero,
      Nat.zero_le, Nat.le_zero, and_true]
    omega

end A193Proof

namespace A193Proof

open OMA.S_oeis_a193020

set_option maxHeartbeats 5000000 in
theorem middleSupport {d b : ℕ} (hd : d ≠ b) (m t : ℕ) (htm : t ≤ m) :
    shuffles (gw d b [0,m] t) (gw d b [0,m] t) = middleOutputs d b m t := by
  ext w
  rw [mem_middleOutputs]
  constructor
  · intro hw
    obtain ⟨gs,s,rfl,hlen⟩ := shuffle_gaps hd _ _ _ _ hw
    obtain ⟨a,x,c,e,rfl⟩ := shape4 _ hlen
    have hb : a = 0 ∧ x ≤ m ∧ m ≤ x+c ∧ x+c ≤ 2*m ∧ t ≤ s ∧ s ≤ 2*t ∧ x+c+e+s = 2*m+2*t := by
      simp only [gw_mem_cc hd, gw_mem_cn hd, gw_mem_nc hd, gw_mem_out_nil hd,
        true_and, Nat.zero_sub, Nat.sub_zero, Nat.le_zero,
        Nat.zero_le, eq_self] at hw
      omega
    refine ⟨x,x+c-m,2*t-s,by omega,by omega,by omega,?_⟩
    have ha : a = 0 := by omega
    have hc : c = m + (x+c-m) - x := by omega
    have he : e = m + (2*t-s) - (x+c-m) := by omega
    have hs : s = 2*t - (2*t-s) := by omega
    exact congrArg₂ (gw d b) (by simp only [List.cons.injEq]; exact ⟨ha,trivial,hc,he,trivial⟩) hs
  · rintro ⟨x,y,j,hx,hy,hj,rfl⟩
    apply (gw_mem_cc hd).2
    left
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_cc hd).2
    right
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_cc hd).2
    left
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_nc hd).2
    refine ⟨by omega, by omega, ?_⟩
    exact (gw_mem_out_nil hd).2 ⟨rfl,rfl,by omega⟩

set_option maxHeartbeats 8000000 in
theorem tripleSupport {d b : ℕ} (hd : d ≠ b) (m : ℕ) :
    shuffles (gw d b [0,m,0] 0) (gw d b [0,m,0] 0) = tripleOutputs d b m := by
  ext w
  rw [mem_tripleOutputs]
  constructor
  · intro hw
    obtain ⟨gs,s,rfl,hlen⟩ := shuffle_gaps hd _ _ _ _ hw
    obtain ⟨a,x,c,e,f,g,rfl⟩ := shape6 _ hlen
    have hb : a = 0 ∧ x ≤ m ∧ m ≤ x+c ∧ x+c+e+f = 2*m ∧ g = 0 ∧ s = 0 := by
      simp only [gw_mem_cc hd, gw_mem_cn hd, gw_mem_nc hd, gw_mem_out_nil hd,
        true_and, Nat.zero_sub, Nat.sub_zero, Nat.le_zero,
        Nat.zero_le, eq_self] at hw
      omega
    refine ⟨x,x+c-m,x+c+e-m,by omega,by omega,by omega,?_⟩
    exact congrArg₂ (gw d b) (by simp only [List.cons.injEq]; exact ⟨by omega,trivial,by omega,by omega,by omega,by omega,trivial⟩) (by omega)
  · rintro ⟨x,u,v,hx,hu,hv,rfl⟩
    apply (gw_mem_cc hd).2
    left
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_cc hd).2
    right
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_cc hd).2
    left
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_cc hd).2
    left
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_nc hd).2
    refine ⟨by omega, by omega, ?_⟩
    apply (gw_mem_nc hd).2
    refine ⟨by omega, by omega, ?_⟩
    exact (gw_mem_out_nil hd).2 ⟨rfl,rfl,by omega⟩

end A193Proof

open A193Proof OMA.S_oeis_a193020

theorem OMA.solution : type_of% @OMA.S_oeis_a193020.main := by
  refine ⟨4, ?_⟩
  intro k hk
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h10 : (1 : ℕ) ≠ 0 := by decide
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have hsub : n + 4 - 1 = n + 3 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp only [a, digitsMinusFive, singleSupport h10, card_singleOutputs _ _ h10]
    omega
  · simp only [a, digitsMinusFour, doubleSupport h10, card_doubleOutputs _ h10, hsub]
    exact congrArg (fun x : ℕ => x / 2) (by ring)
  · simp only [a, digitsMinusThree, singleSupport h10, card_singleOutputs _ _ h10]
    omega
  · simp only [a, digitsMinusTwo, singleSupport h10, card_singleOutputs _ _ h10]
    omega
  · simp only [a, digitsMinusOne, constantCard]
  · simp only [a, digitsPower, singleSupport h01, card_singleOutputs _ _ h01]
    omega
  · simp only [a, digitsPlusOne, middleSupport h01 _ 0 (Nat.zero_le _),
      card_middleOutputs _ _ h01]
    ring
  · simp only [a, digitsPlusTwo, middleSupport h01 (n+2) 1 (by omega),
      card_middleOutputs _ _ h01, hsub]
    ring
  · simp only [a, digitsPlusThree, tripleSupport h01, card_tripleOutputs _ h01, hsub]
    rw [← Nat.mul_div_assoc _ (Nat.two_dvd_mul_add_one (n+3))]
    exact congrArg (fun x : ℕ => x / 2) (by ring)
