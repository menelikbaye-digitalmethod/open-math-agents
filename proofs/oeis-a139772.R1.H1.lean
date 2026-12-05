import OMAReductions.R_oeis_a139772_R1

-- Credit: @JohannesDav

section

namespace OMA.S_oeis_a139772

open Finset

private abbrev Cell := ℕ × ℕ
private abbrev Tile := ℕ × ℕ × Bool

private def weight (c : Cell) := c.1 + c.2

private noncomputable def firstCell (B : Finset Cell) : Cell :=
  if h : B.Nonempty then (B.exists_min_image weight h).choose else (0,0)

private theorem firstCell_spec {B : Finset Cell} (h : B.Nonempty) :
    firstCell B ∈ B ∧ ∀ d ∈ B, weight (firstCell B) ≤ weight d := by
  simpa [firstCell, h] using (B.exists_min_image weight h).choose_spec

private theorem corner_in (p : Tile) : (p.1, p.2.1) ∈ cells p := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [cells]

private theorem tile_card (p : Tile) : (cells p).card = 3 := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [cells, Finset.card_insert_of_notMem]

private theorem at_corner {p : Tile} {c : Cell} (hc : c ∈ cells p)
    (h : weight c ≤ weight (p.1,p.2.1)) : (p.1,p.2.1) = c := by
  rcases p with ⟨i,j,b⟩
  rcases c with ⟨u,v⟩
  cases b <;> simp_all [weight, cells] <;> omega

private noncomputable def builds : ℕ → Finset Cell → Finset (Finset Tile)
  | 0, _ => {∅}
  | k+1, B =>
    let c := firstCell B
    let branch := fun b =>
      let p : Tile := (c.1,c.2,b)
      (builds k (B \ cells p)).image (insert p)
    branch false ∪ branch true

private theorem builds_bound (k : ℕ) (B : Finset Cell) : (builds k B).card ≤ 2^k := by
  induction k generalizing B with
  | zero => simp [builds]
  | succ k ih =>
    simp only [builds, pow_succ]
    refine (card_union_le _ _).trans ?_
    have hf := (card_image_le (f := insert ((firstCell B).1,(firstCell B).2,false))
      (s := builds k (B \ cells ((firstCell B).1,(firstCell B).2,false)))).trans (ih _)
    have ht := (card_image_le (f := insert ((firstCell B).1,(firstCell B).2,true))
      (s := builds k (B \ cells ((firstCell B).1,(firstCell B).2,true)))).trans (ih _)
    omega

private theorem covered_builds (k : ℕ) {S : Finset Tile} (hcard : S.card = k)
    (hd : (S : Set Tile).PairwiseDisjoint cells) :
    S ∈ builds k (S.biUnion cells) := by
  induction k generalizing S with
  | zero =>
    simp_all [builds]
  | succ k ih =>
    obtain ⟨u,hu⟩ := S.card_pos.mp (by omega)
    let B := S.biUnion cells
    have hB : B.Nonempty := ⟨_, mem_biUnion.mpr ⟨u,hu,corner_in u⟩⟩
    have hf := firstCell_spec hB
    obtain ⟨p,hp,hpc⟩ := mem_biUnion.mp hf.1
    have he := at_corner hpc (hf.2 _ (mem_biUnion.mpr ⟨p,hp,corner_in p⟩))
    have herase : (S.erase p).biUnion cells = B \ cells p := by
      ext c
      constructor
      · intro hc
        obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
        obtain ⟨hqp,hq⟩ := mem_erase.mp hq
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨q,hq,hqc⟩, disjoint_left.mp (hd hq hp hqp) hqc⟩
      · intro hc
        obtain ⟨hc,hcp⟩ := mem_sdiff.mp hc
        obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
        exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨by rintro rfl; contradiction,hq⟩,hqc⟩
    have hm := ih (S := S.erase p) (by rw [card_erase_of_mem hp,hcard]; omega)
      (fun _ hq _ hr hne => hd (mem_of_mem_erase hq) (mem_of_mem_erase hr) hne)
    rw [herase] at hm
    have hi : S ∈ (builds k (B \ cells p)).image (insert p) :=
      mem_image.mpr ⟨S.erase p, hm, insert_erase hp⟩
    have hp' : p = ((firstCell B).1,(firstCell B).2,p.2.2) := by
      rw [← he]
    change S ∈ _ ∪ _
    cases hb : p.2.2
    · exact mem_union_left _ (by simpa only [hp'.trans (by rw [hb])] using hi)
    · exact mem_union_right _ (by simpa only [hp'.trans (by rw [hb])] using hi)

theorem tiling_upper_eight (n : ℕ) : a n ≤ 8 ^ (n^2) := by
  classical
  let B := range (3*n) ×ˢ range (3*n)
  have hall : (placements n).powerset.filter (fun S =>
      ∀ c ∈ B, (S.filter (fun p => c ∈ cells p)).card = 1) ⊆ builds (3*n^2) B := by
    intro S hS
    obtain ⟨hs,hcov⟩ := mem_filter.mp hS
    have hinside {p : Tile} (hp : p ∈ S) {c : Cell} (hc : c ∈ cells p) : c ∈ B := by
      have hm := (mem_filter.mp (mem_powerset.mp hs hp)).2 c hc
      simpa [B] using hm
    have hB : S.biUnion cells = B := by
      ext c
      constructor
      · intro hc
        obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
        exact hinside hp hc
      · intro hc
        obtain ⟨p,hp,-⟩ := card_eq_one_iff_existsUnique.mp (hcov c hc)
        exact mem_biUnion.mpr ⟨p,mem_filter.mp hp⟩
    have hd : (S : Set Tile).PairwiseDisjoint cells := by
      intro p hp q hq hne
      apply disjoint_left.mpr
      intro c hcp hcq
      obtain ⟨r,_,hr⟩ := card_eq_one_iff_existsUnique.mp (hcov c (hinside hp hcp))
      exact hne ((hr p (mem_filter.mpr ⟨hp,hcp⟩)).trans (hr q (mem_filter.mpr ⟨hq,hcq⟩)).symm)
    have hcount := card_biUnion hd
    rw [hB] at hcount
    simp [B,tile_card] at hcount
    have hcard : S.card = 3*n^2 := by nlinarith
    rw [← hB]
    exact covered_builds _ hcard hd
  calc
    a n ≤ (builds (3*n^2) B).card := card_le_card hall
    _ ≤ 2^(3*n^2) := builds_bound _ _
    _ = 8^(n^2) := by rw [pow_mul]; norm_num

end OMA.S_oeis_a139772
end

section

namespace TrimerBlocks
open OMA.S_oeis_a139772
abbrev Place := ℕ × ℕ × Bool
abbrev Cell := ℕ × ℕ

private def origin (p : Place) : Cell := (p.1,p.2.1)
private theorem origin_mem (p : Place) : origin p ∈ cells p := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [origin,cells]

private theorem in_placements (n : ℕ) (p : Place) :
    p ∈ placements n ↔ ∀ c ∈ cells p, c.1 < 3*n ∧ c.2 < 3*n := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨hi,hj⟩ := h _ (origin_mem p)
    exact Finset.mem_filter.mpr ⟨by simpa [origin] using And.intro hi hj,h⟩

private noncomputable def tilings (n : ℕ) :=
  (placements n).powerset.filter (fun S =>
    ∀ c ∈ Finset.range (3*n) ×ˢ Finset.range (3*n),
      (S.filter (fun p => c ∈ cells p)).card = 1)

private abbrev Tile (n : ℕ) := ↥(tilings n)

private theorem valid (n : ℕ) (S : Finset Place) :
    S ∈ tilings n ↔ S ⊆ placements n ∧ ∀ c : Cell, c.1 < 3*n → c.2 < 3*n →
      ∃! p, p ∈ S ∧ c ∈ cells p := by
  classical
  simp [tilings,Finset.card_eq_one_iff_existsUnique,and_imp]

private def offset (i j : ℕ) (c : Cell) : Cell := (i+c.1,j+c.2)
private def shift (i j : ℕ) (p : Place) : Place := (i+p.1,j+p.2.1,p.2.2)

private theorem shifted_cells (i j : ℕ) (p : Place) :
    cells (shift i j p) = (cells p).image (offset i j) := by
  rcases p with ⟨x,y,b⟩
  cases b <;> simp [cells,shift,offset,Nat.add_assoc]

private theorem shift_injective (i j : ℕ) : Function.Injective (shift i j) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [shift] using h

private theorem offset_injective (i j : ℕ) : Function.Injective (offset i j) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [offset] using h

private def horizontal (c : Cell) : Place := (c.1,3*(c.2/3),true)

private theorem horizontal_mem (c : Cell) : c ∈ cells (horizontal c) := by
  rcases c with ⟨x,y⟩
  simp [horizontal,cells]
  omega

private theorem horizontal_decode {c d : Cell} (h : d ∈ cells (horizontal c)) :
    horizontal d = horizontal c := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  simp [horizontal,cells] at h ⊢
  omega

private theorem horizontal_inside {c d : Cell} {n : ℕ} (h : d ∈ cells (horizontal c)) :
    (c.1 < 3*n ∧ c.2 < 3*n) ↔ (d.1 < 3*n ∧ d.2 < 3*n) := by
  rcases c with ⟨x,y⟩
  rcases d with ⟨u,v⟩
  simp [horizontal,cells] at h ⊢
  omega

private abbrev Grid (k : ℕ) := Fin k × Fin k
private def inside (m k : ℕ) (c : Cell) : Prop :=
  c.1 < (3*m)*k ∧ c.2 < (3*m)*k

private def step (m : ℕ) {k : ℕ} (b : Grid k) : Cell → Cell :=
  offset ((3*m)*b.1.val) ((3*m)*b.2.val)

private def embed (m : ℕ) {k : ℕ} (b : Grid k) : Place → Place :=
  shift ((3*m)*b.1.val) ((3*m)*b.2.val)

private theorem step_inside {m k : ℕ} (b : Grid k) {d : Cell}
    (hd : d.1 < 3*m ∧ d.2 < 3*m) : inside m k (step m b d) := by
  have aux (i : Fin k) (t : ℕ) (ht : t < 3*m) : (3*m)*i.val+t < (3*m)*k := by
    calc _ < (3*m)*(i.val+1) := by rw [Nat.mul_add]; omega
         _ ≤ (3*m)*k := Nat.mul_le_mul_left _ i.isLt
  exact ⟨aux _ _ hd.1,aux _ _ hd.2⟩

private theorem recover_index {m k : ℕ} {b e : Grid k} {c d : Cell} (hm : 0 < m)
    (hc : c.1 < 3*m ∧ c.2 < 3*m) (hd : d.1 < 3*m ∧ d.2 < 3*m)
    (h : step m b c = step m e d) : b = e := by
  have hw : 0 < 3*m := by omega
  have hx := congrArg (fun x : Cell => x.1/(3*m)) h
  have hy := congrArg (fun x : Cell => x.2/(3*m)) h
  apply Prod.ext <;> apply Fin.ext
  · simpa [step,offset,Nat.mul_add_div hw,Nat.div_eq_of_lt hc.1,Nat.div_eq_of_lt hd.1] using hx
  · simpa [step,offset,Nat.mul_add_div hw,Nat.div_eq_of_lt hc.2,Nat.div_eq_of_lt hd.2] using hy

private theorem locate {m k : ℕ} (hm : 0 < m) (c : Cell) (hc : inside m k c) :
    ∃ (b : Grid k) (d : Cell), (d.1 < 3*m ∧ d.2 < 3*m) ∧ c = step m b d := by
  have hw : 0 < 3*m := by omega
  let index (u : ℕ) (hu : u < (3*m)*k) : Fin k :=
    ⟨u/(3*m), (Nat.div_lt_iff_lt_mul hw).mpr (by simpa [Nat.mul_comm] using hu)⟩
  refine ⟨(index _ hc.1,index _ hc.2),(c.1%(3*m),c.2%(3*m)),⟨Nat.mod_lt _ hw,Nat.mod_lt _ hw⟩,?_⟩
  exact Prod.ext (Nat.div_add_mod _ _).symm (Nat.div_add_mod _ _).symm

private def core {m k : ℕ} (F : Grid k → Tile m) (q : Place) :=
  ∃ (b : Grid k) (p : Place), p ∈ (F b).val ∧ q = embed m b p

private theorem cell_preimage {m k : ℕ} {F : Grid k → Tile m} {b : Grid k} {p : Place}
    (hp : p ∈ (F b).val) {c : Cell} (hc : c ∈ cells (embed m b p)) :
    ∃ d ∈ cells p, (d.1 < 3*m ∧ d.2 < 3*m) ∧ step m b d = c := by
  rw [embed,shifted_cells] at hc
  obtain ⟨d,hd,he⟩ := Finset.mem_image.mp hc
  have h := (valid m _).mp (F b).property
  exact ⟨d,hd,(in_placements m p).mp (h.1 hp) d hd,he⟩

private theorem core_inside {m k : ℕ} {F : Grid k → Tile m}
    {q : Place} (hq : core F q) {c : Cell} (hc : c ∈ cells q) : inside m k c := by
  obtain ⟨b,p,hp,rfl⟩ := hq
  obtain ⟨d,_,hd,rfl⟩ := cell_preimage hp hc
  exact step_inside _ hd

private theorem core_unique {m k : ℕ} (F : Grid k → Tile m) (hm : 0 < m)
    (c : Cell) (hc : inside m k c) : ∃! q, core F q ∧ c ∈ cells q := by
  obtain ⟨b,d,hd,rfl⟩ := locate hm c hc
  obtain ⟨p,⟨hp,hcell⟩,huniq⟩ := ((valid m _).mp (F b).property).2 d hd.1 hd.2
  refine ⟨embed m b p,⟨⟨b,p,hp,rfl⟩,?_⟩,?_⟩
  · rw [embed,shifted_cells]
    exact Finset.mem_image.mpr ⟨d,hcell,rfl⟩
  · rintro _ ⟨⟨e,t,ht,rfl⟩,h⟩
    obtain ⟨d',hd',hsmall,he⟩ := cell_preimage ht h
    have hb := recover_index hm hsmall hd he
    subst e
    have he' := offset_injective _ _ he
    subst d'
    rw [huniq t ⟨ht,hd'⟩]

private def extra (m k : ℕ) (q : Place) : Prop :=
  ∃ c : Cell, ¬ inside m k c ∧ q = horizontal c

private theorem horizontal_region {m k : ℕ} {c d : Cell} (h : d ∈ cells (horizontal c)) :
    inside m k c ↔ inside m k d := by
  simpa [inside,Nat.mul_assoc] using (horizontal_inside (n := m*k) h)

private theorem extra_outside {m k : ℕ} {q : Place} (hq : extra m k q)
    {c : Cell} (hc : c ∈ cells q) : ¬ inside m k c := by
  obtain ⟨d,hd,rfl⟩ := hq
  exact fun h => hd ((horizontal_region hc).mpr h)

private theorem core_allowed {m k n : ℕ} (hfit : m*k ≤ n) {F : Grid k → Tile m}
    {p : Place} (hp : core F p) : p ∈ placements n := by
  apply (in_placements n p).mpr
  intro c hc
  have hin := core_inside hp hc
  have hle : (3*m)*k ≤ 3*n := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 3 hfit
  exact ⟨lt_of_lt_of_le hin.1 hle,lt_of_lt_of_le hin.2 hle⟩

private noncomputable def combined {m k : ℕ} (n : ℕ) (F : Grid k → Tile m) : Finset Place := by
  classical
  exact (placements n).filter (fun q => core F q ∨ extra m k q)

private theorem combined_valid {m k n : ℕ} (hm : 0 < m) (hfit : m*k ≤ n)
    (F : Grid k → Tile m) : combined n F ∈ tilings n := by
  classical
  apply (valid n _).mpr
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro c hcx hcy
  by_cases hc : inside m k c
  · obtain ⟨q,⟨hq,hcell⟩,hu⟩ := core_unique F hm c hc
    refine ⟨q,⟨Finset.mem_filter.mpr ⟨core_allowed hfit hq,Or.inl hq⟩,hcell⟩,?_⟩
    rintro r ⟨hr,hcell'⟩
    rcases (Finset.mem_filter.mp hr).2 with hr | hr
    · exact hu _ ⟨hr,hcell'⟩
    · exact False.elim (extra_outside hr hcell' hc)
  · have hin : horizontal c ∈ placements n := by
      apply (in_placements n _).mpr
      intro d hd
      exact (horizontal_inside hd).mp ⟨hcx,hcy⟩
    refine ⟨horizontal c,⟨Finset.mem_filter.mpr ⟨hin,Or.inr ⟨c,hc,rfl⟩⟩,horizontal_mem c⟩,?_⟩
    rintro r ⟨hr,hcell⟩
    rcases (Finset.mem_filter.mp hr).2 with hr | ⟨d,_,rfl⟩
    · exact False.elim (hc (core_inside hr hcell))
    · exact (horizontal_decode hcell).symm

private noncomputable def assemble {m k n : ℕ} (hm : 0 < m) (hfit : m*k ≤ n)
    (F : Grid k → Tile m) : Tile n :=
  ⟨combined n F, combined_valid hm hfit F⟩

private theorem recover_choice {m k n : ℕ} (hm : 0 < m) (hfit : m*k ≤ n)
    {F G : Grid k → Tile m} (h : assemble hm hfit F = assemble hm hfit G)
    (b : Grid k) {p : Place} (hp : p ∈ (F b).val) : p ∈ (G b).val := by
  classical
  let q := embed m b p
  have hcore : core F q := ⟨b,p,hp,rfl⟩
  have hq : q ∈ combined n F := Finset.mem_filter.mpr ⟨core_allowed hfit hcore,Or.inl hcore⟩
  have heq : combined n F = combined n G := congrArg Subtype.val h
  rw [heq] at hq
  rcases (Finset.mem_filter.mp hq).2 with ⟨e,t,ht,he⟩ | he
  · have hp' := (in_placements m p).mp (((valid m _).mp (F b).property).1 hp) _ (origin_mem p)
    have ht' := (in_placements m t).mp (((valid m _).mp (G e).property).1 ht) _ (origin_mem t)
    have he' : step m b (origin p) = step m e (origin t) := congrArg origin he
    have hb := recover_index hm hp' ht' he'
    subst e
    have he'' := shift_injective _ _ he
    exact he'' ▸ ht
  · exact False.elim (extra_outside he (origin_mem q) (core_inside hcore (origin_mem q)))

theorem blocks {m N : ℕ} (hm : 0 < m) : a m ^ ((N/m)^2) ≤ a N := by
  classical
  have hf := Nat.mul_div_le N m
  have hi : Function.Injective (assemble hm hf) := by
    intro F G h
    funext b
    apply Subtype.ext
    ext p
    exact ⟨recover_choice hm hf h b,recover_choice hm hf h.symm b⟩
  have hcard := Fintype.card_le_of_injective _ hi
  have card_tile (u : ℕ) : Fintype.card (Tile u) = a u := Fintype.card_coe _
  have card_grid (k : ℕ) : Fintype.card (Grid k) = k^2 := by
    simp [Grid,pow_two]
  simpa only [Fintype.card_fun,card_tile,card_grid] using hcard

end TrimerBlocks
end

section

namespace SquareEntropy
open Filter Topology

noncomputable def density (a : ℕ → ℕ) (m : ℕ) : ℝ := Real.log (a m) / (m : ℝ)^2

noncomputable def entropy (a : ℕ → ℕ) : ℝ := sSup (density a '' Set.Ioi 0)

private theorem bounded {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n)
    (hbound : ∀ n, a n ≤ 8^(n^2)) : BddAbove (density a '' Set.Ioi 0) := by
  use Real.log 8
  rintro _ ⟨m,hm,rfl⟩
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  apply (div_le_iff₀ (sq_pos_of_pos hm')).mpr
  have hpow : (a m : ℝ) ≤ (8 : ℝ)^(m^2) := by exact_mod_cast hbound m
  have H := Real.log_le_log (by exact_mod_cast hpos m) hpow
  rw [Real.log_pow] at H
  simpa [mul_comm] using H

theorem tendsto_density {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n)
    (hbound : ∀ n, a n ≤ 8^(n^2))
    (hblock : ∀ m N, 0 < m → a m ^ ((N/m)^2) ≤ a N) :
    Tendsto (density a) atTop (𝓝 (entropy a)) := by
  have hB := bounded hpos hbound
  have hne : (density a '' Set.Ioi 0).Nonempty :=
    ⟨density a 1,1,by simp,rfl⟩
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨m,hm,rfl⟩,hx⟩ := (lt_csSup_iff hB hne).mp hx
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have hh := (tendsto_nat_floor_div_atTop (R := ℝ)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.atTop_div_const hm')
    have hr : Tendsto (fun n : ℕ => ((n/m:ℕ):ℝ)/n) atTop (𝓝 (1/(m:ℝ))) := by
      apply (hh.div_const (m:ℝ)).congr'
      filter_upwards with n
      simp only [Function.comp_apply,Nat.floor_div_eq_div]
      field_simp
    have ht : Tendsto (fun n : ℕ => Real.log (a m) * (((n/m:ℕ):ℝ)/n)^2)
        atTop (𝓝 (density a m)) := by
      simpa [density,div_pow,div_eq_mul_inv] using (hr.pow 2).const_mul (Real.log (a m))
    filter_upwards [(tendsto_order.mp ht).1 _ hx] with n hn
    apply hn.trans_le
    rw [density, div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hb : (a m : ℝ)^((n/m)^2) ≤ a n := by exact_mod_cast hblock m n hm
    have H := Real.log_le_log (pow_pos (by exact_mod_cast hpos m) _) hb
    rw [Real.log_pow] at H
    simpa [mul_comm] using H
  · intro x hx
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (le_csSup hB ⟨n, hn, rfl⟩).trans_lt hx

theorem two_le_exp {a : ℕ → ℕ} (hpos : ∀ n, 0 < a n)
    (hbound : ∀ n, a n ≤ 8^(n^2)) (h1 : 2 ≤ a 1) : 2 ≤ Real.exp (entropy a) := by
  have H : density a 1 ≤ entropy a := le_csSup (bounded hpos hbound) ⟨1,by simp,rfl⟩
  have hlog : Real.log 2 ≤ Real.log (a 1) := Real.log_le_log (by norm_num) (by exact_mod_cast h1)
  have := Real.exp_le_exp.mpr (hlog.trans (by simpa [density] using H))
  simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using this

end SquareEntropy
end

section

namespace TrimerExact
open OMA.S_oeis_a139772 Finset

private abbrev Cell := ℕ × ℕ
private abbrev Tile := ℕ × ℕ × Bool

private def Covers (B : Finset Cell) (S : Finset Tile) : Prop :=
  S.biUnion cells = B ∧ (S : Set Tile).PairwiseDisjoint cells

private noncomputable def family (n : ℕ) (B : Finset Cell) : Finset (Finset Tile) := by
  classical
  exact (placements n).powerset.filter (Covers B)

private theorem mem_family {n B S} :
    S ∈ family n B ↔ S ⊆ placements n ∧ Covers B S := by
  classical
  simp [family]

private theorem board_eq (n : ℕ) :
    a n = (family n (range (3*n) ×ˢ range (3*n))).card := by
  unfold a
  congr 1
  ext S
  rw [mem_family, mem_filter, mem_powerset]
  refine and_congr_right fun hs => ?_
  constructor
  · intro h
    have hinside {p : Tile} (hp : p ∈ S) {c : Cell} (hc : c ∈ cells p) :
        c ∈ range (3*n) ×ˢ range (3*n) := by
      simpa using (mem_filter.mp (hs hp)).2 c hc
    constructor
    · ext c
      constructor
      · intro hc
        obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hc
        exact hinside hp hc
      · intro hc
        obtain ⟨p,hp,-⟩ := card_eq_one_iff_existsUnique.mp (h c hc)
        exact mem_biUnion.mpr ⟨p,mem_filter.mp hp⟩
    · intro p hp q hq hne
      apply disjoint_left.mpr
      intro c hcp hcq
      obtain ⟨r,_,hr⟩ := card_eq_one_iff_existsUnique.mp (h c (hinside hp hcp))
      exact hne ((hr p (mem_filter.mpr ⟨hp,hcp⟩)).trans (hr q (mem_filter.mpr ⟨hq,hcq⟩)).symm)
  · rintro ⟨he,hd⟩ c hc
    rw [← he] at hc
    obtain ⟨p,hp,hcp⟩ := mem_biUnion.mp hc
    apply card_eq_one_iff_existsUnique.mpr
    refine ⟨p,mem_filter.mpr ⟨hp,hcp⟩,?_⟩
    intro q hq
    obtain ⟨hq,hcq⟩ := mem_filter.mp hq
    by_contra hne
    exact disjoint_left.mp (hd hq hp hne) hcq hcp

private def origin (p : Tile) : Cell := (p.1,p.2.1)
private theorem origin_mem (p : Tile) : origin p ∈ cells p := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [cells,origin]

private theorem family_empty (n : ℕ) : (family n ∅).card = 1 := by
  have he : family n ∅ = {∅} := by
    ext S
    rw [mem_family,mem_singleton]
    constructor
    · rintro ⟨_,hu,_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hm : origin t ∈ S.biUnion cells := mem_biUnion.mpr ⟨t,ht,origin_mem t⟩
      simp [hu] at hm
    · rintro rfl
      simp [Covers]
  simp [he]

private theorem remove_tile {n B S p} (hS : S ∈ family n B) (hp : p ∈ S) :
    S.erase p ∈ family n (B \ cells p) := by
  obtain ⟨hsub,hu,hd⟩ := mem_family.mp hS
  refine mem_family.mpr ⟨(erase_subset _ _).trans hsub,?_,?_⟩
  · ext c
    constructor
    · intro hc
      obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
      obtain ⟨hqp,hq⟩ := mem_erase.mp hq
      exact mem_sdiff.mpr ⟨hu ▸ mem_biUnion.mpr ⟨q,hq,hqc⟩, disjoint_left.mp (hd hq hp hqp) hqc⟩
    · intro hc
      obtain ⟨hc,hcp⟩ := mem_sdiff.mp hc
      rw [← hu] at hc
      obtain ⟨q,hq,hqc⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨q,mem_erase.mpr ⟨by rintro rfl; contradiction,hq⟩,hqc⟩
  · exact fun _ hq _ hr hne => hd (mem_of_mem_erase hq) (mem_of_mem_erase hr) hne

private theorem add_tile {n B S p} (hp : p ∈ placements n) (hc : cells p ⊆ B)
    (hS : S ∈ family n (B \ cells p)) : insert p S ∈ family n B := by
  obtain ⟨hsub,hu,hd⟩ := mem_family.mp hS
  refine mem_family.mpr ⟨insert_subset hp hsub,?_,?_⟩
  · rw [biUnion_insert,hu,union_sdiff_of_subset hc]
  · have disj q (hq : q ∈ S) : Disjoint (cells q) (cells p) := by
      apply disjoint_left.mpr
      intro c hc
      have hm : c ∈ S.biUnion cells := mem_biUnion.mpr ⟨q,hq,hc⟩
      exact (mem_sdiff.mp (hu ▸ hm)).2
    rw [coe_insert,Set.pairwiseDisjoint_insert]
    exact ⟨hd,fun q hq _ => (disj q hq).symm⟩

private theorem count_branch {n B} (p : Tile) :
    ((family n B).filter (fun S => p ∈ S)).card =
      if p ∈ placements n ∧ cells p ⊆ B then (family n (B \ cells p)).card else 0 := by
  classical
  split_ifs with h
  · refine card_bij' (fun S _ => S.erase p) (fun T _ => insert p T) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hS,hp⟩ := mem_filter.mp hS
      exact remove_tile hS hp
    · intro T hT
      exact mem_filter.mpr ⟨add_tile h.1 h.2 hT,mem_insert_self _ _⟩
    · intro S hS
      exact insert_erase (mem_filter.mp hS).2
    · intro T hT
      have hu := (mem_family.mp hT).2.1
      have hp : p ∉ T := by
        intro hm
        have H : origin p ∈ T.biUnion cells := mem_biUnion.mpr ⟨p,hm,origin_mem p⟩
        exact (mem_sdiff.mp (hu ▸ H)).2 (origin_mem p)
      simp [hp]
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro S hS
    obtain ⟨hS,hp⟩ := mem_filter.mp hS
    obtain ⟨hsub,hu,_⟩ := mem_family.mp hS
    exact h ⟨hsub hp,fun c hc => hu ▸ mem_biUnion.mpr ⟨p,hp,hc⟩⟩

private theorem count_split {n B} (c : Cell) (hc : c ∈ B)
    (hfront : ∀ p : Tile, c ∈ cells p → origin p ∈ B → origin p = c) :
    (family n B).card =
      (if (c.1,c.2,false) ∈ placements n ∧ cells (c.1,c.2,false) ⊆ B then
        (family n (B \ cells (c.1,c.2,false))).card else 0) +
      (if (c.1,c.2,true) ∈ placements n ∧ cells (c.1,c.2,true) ⊆ B then
        (family n (B \ cells (c.1,c.2,true))).card else 0) := by
  let A (b : Bool) := (family n B).filter (fun S => (c.1,c.2,b) ∈ S)
  have hU : family n B = A false ∪ A true := by
    ext S
    constructor
    · intro hS
      have hu := (mem_family.mp hS).2.1
      obtain ⟨p,hp,hpc⟩ := mem_biUnion.mp (hu.symm ▸ hc)
      have hcorner := hfront p hpc (hu ▸ mem_biUnion.mpr ⟨p,hp,origin_mem p⟩)
      have he : p = (c.1,c.2,p.2.2) := by rw [← hcorner]; rfl
      cases hb : p.2.2
      · exact mem_union_left _ (mem_filter.mpr ⟨hS,he.trans (by rw [hb]) ▸ hp⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hS,he.trans (by rw [hb]) ▸ hp⟩)
    · intro hS
      rcases mem_union.mp hS with h | h <;> exact (mem_filter.mp h).1
  have hD : Disjoint (A false) (A true) := by
    apply disjoint_left.mpr
    intro S hf ht
    obtain ⟨hS,hf⟩ := mem_filter.mp hf
    have h := (mem_family.mp hS).2.2 hf (mem_filter.mp ht).2 (by simp)
    exact disjoint_left.mp h (origin_mem _) (origin_mem _)
  calc
    _ = (A false ∪ A true).card := congrArg card hU
    _ = (A false).card + (A true).card := card_union_of_disjoint hD
    _ = _ := by simp only [A,count_branch]

private def square (w : ℕ) := range w ×ˢ range w
private def board (w m : ℕ) : Finset Cell :=
  (square w).filter (fun c => m.testBit (w*c.1+c.2))

private theorem mem_board {w m r c : ℕ} :
    (r,c) ∈ board w m ↔ r < w ∧ c < w ∧ m.testBit (w*r+c) := by
  simp [board,square,and_assoc]

private def lead (m : ℕ) := (m ^^^ (m-1)).log2
private def blocked (w m r c : ℕ) : Bool := !m.testBit (w*r+c)
private def pivotOK (w m r c : ℕ) : Bool :=
  r < w && c < w && m.testBit (w*r+c) &&
  (r < 1 || blocked w m (r-1) c) && (r < 2 || blocked w m (r-2) c) &&
  (c < 1 || blocked w m r (c-1)) && (c < 2 || blocked w m r (c-2))

private theorem pivot_spec {w m r c} (h : pivotOK w m r c) :
    (r,c) ∈ board w m ∧
      ∀ p : Tile, (r,c) ∈ cells p → origin p ∈ board w m → origin p = (r,c) := by
  simp only [pivotOK, blocked, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨hr,hc⟩,hb⟩,hv1⟩,hv2⟩,hh1⟩,hh2⟩ := h
  refine ⟨mem_board.mpr ⟨hr,hc,hb⟩,?_⟩
  rintro ⟨x,y,b⟩ hxy hm
  obtain ⟨_,_,ht⟩ := mem_board.mp hm
  cases b <;> simp [cells,origin] at hxy ⊢ <;>
    rcases hxy with h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> simp_all

private def extent (w r c : ℕ) (b : Bool) : Bool :=
  if b then r < w && c+2 < w else r+2 < w && c < w
private def tileBits (w r c : ℕ) (b : Bool) : ℕ :=
  if b then 2^(w*r+c) ||| 2^(w*r+(c+1)) ||| 2^(w*r+(c+2))
  else 2^(w*r+c) ||| 2^(w*(r+1)+c) ||| 2^(w*(r+2)+c)

private def fits (w m r c : ℕ) (b : Bool) : Bool :=
  extent w r c b && m.testBit (w*r+c) &&
    (if b then m.testBit (w*r+(c+1)) && m.testBit (w*r+(c+2))
     else m.testBit (w*(r+1)+c) && m.testBit (w*(r+2)+c))

private theorem tile_bit_spec {w r c x y : ℕ} {b : Bool} (he : extent w r c b)
    (_hx : x < w) (hy : y < w) :
    (tileBits w r c b).testBit (w*x+y) ↔ (x,y) ∈ cells (r,c,b) := by
  have uniq {u v : ℕ} (hv : v < w) : w*x+y = w*u+v ↔ x=u ∧ y=v := by
    constructor
    · intro h
      have hmod := congrArg (· % w) h
      simp [Nat.add_mod,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hv] at hmod
      subst v
      exact ⟨Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) (Nat.add_right_cancel h),rfl⟩
    · rintro ⟨rfl,rfl⟩; rfl
  have U {u v : ℕ} (hv : v < w) : w*u+v = w*x+y ↔ x=u ∧ y=v := eq_comm.trans (uniq hv)
  cases b <;> simp [extent] at he <;>
    simp only [tileBits,Bool.false_eq_true,if_false,if_true,Nat.testBit_or,
      Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,
      cells,mem_insert,mem_singleton,Prod.mk.injEq] <;>
    simp only [U (show c<w by omega),or_assoc]
  simp only [U (show c+1<w by omega),U (show c+2<w by omega)]

private theorem extent_of_fits {w m r c b} (h : fits w m r c b) : extent w r c b := by
  simp [fits] at h
  exact h.1.1

private theorem fits_spec {n m r c b} :
    fits (3*n) m r c b ↔
      (r,c,b) ∈ placements n ∧ cells (r,c,b) ⊆ board (3*n) m := by
  have hp : (r,c,b) ∈ placements n ↔ extent (3*n) r c b := by
    have hmem (p : Tile) : p ∈ placements n ↔ ∀ d ∈ cells p, d.1 < 3*n ∧ d.2 < 3*n := by
      constructor
      · intro h; exact (mem_filter.mp h).2
      · intro h
        have hi := h _ (origin_mem p)
        exact mem_filter.mpr ⟨by simpa [origin] using hi,h⟩
    rw [hmem]
    cases b <;> simp [extent,cells] <;> omega
  rw [hp]
  cases b <;> simp [fits,extent,cells,insert_subset_iff,mem_board] <;> grind

private theorem erase_mask {w m r c b} (hf : fits w m r c b) (hs : cells (r,c,b) ⊆ board w m) :
    board w (m ^^^ tileBits w r c b) = board w m \ cells (r,c,b) := by
  ext ⟨x,y⟩
  simp only [mem_board,mem_sdiff,Nat.testBit_xor]
  by_cases hx : x < w <;> by_cases hy : y < w <;> simp_all only [false_and,true_and,and_false]
  have ht := tile_bit_spec (extent_of_fits hf) hx hy (x:=x) (y:=y)
  have hbit : (x,y) ∈ cells (r,c,b) → m.testBit (w*x+y) := fun h => (mem_board.mp (hs h)).2.2
  cases hm : m.testBit (w*x+y) <;> cases hb : (tileBits w r c b).testBit (w*x+y) <;> simp_all

private noncomputable def answer (n m : ℕ) := (family n (board (3*n) m)).card

private theorem answer_zero (n : ℕ) : answer n 0 = 1 := by
  have h : board (3*n) 0 = ∅ := by ext ⟨x,y⟩; simp [mem_board]
  simpa [answer,h] using family_empty n

private theorem answer_step {n m r c} (hp : pivotOK (3*n) m r c) :
    answer n m =
      (if fits (3*n) m r c false then answer n (m ^^^ tileBits (3*n) r c false) else 0) +
      (if fits (3*n) m r c true then answer n (m ^^^ tileBits (3*n) r c true) else 0) := by
  obtain ⟨hm,hf⟩ := pivot_spec hp
  rw [answer,count_split (r,c) hm hf]
  simp only [← fits_spec]
  congr 1 <;> split <;> rename_i h
  · rw [answer,erase_mask h (fits_spec.mp h).2]
  · rfl
  · rw [answer,erase_mask h (fits_spec.mp h).2]
  · rfl

private theorem full_board : board 9 (2^81-1) = square 9 := by
  have h : ∀ i j : Fin 9, (2^81-1 : ℕ).testBit (9*i.val+j.val) := by decide +kernel
  ext ⟨x,y⟩
  simp only [mem_board,square,mem_product,mem_range]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h' => ⟨h'.1,h'.2,h ⟨x,h'.1⟩ ⟨y,h'.2⟩⟩⟩

private theorem a_three_eq : a 3 = answer 3 (2^81-1) := by
  rw [board_eq,answer,show 3*3=9 by decide,full_board]
  rfl
private inductive Tab
  | e
  | N (m v : ℕ) (l r : Tab)

open Tab

private def lookup (m : ℕ) : Tab → Option ℕ
  | e => none
  | N k v l r => if m = k then some v else if m < k then lookup m l else lookup m r

private def nodeOK (w : ℕ) (all : Tab) (m v : ℕ) : Bool :=
  if m = 0 then v == 1 else
    let r := lead m / w
    let c := lead m % w
    let branch (b : Bool) :=
      if fits w m r c b then
        let k := m ^^^ tileBits w r c b
        if k < m then lookup k all else none
      else some 0
    pivotOK w m r c && (Option.map₂ (· + ·) (branch false) (branch true) == some v)

private def checks (w : ℕ) (all : Tab) : Tab → Bool
  | e => true
  | N m v l r => nodeOK w all m v && checks w all l && checks w all r

private theorem checked_lookup {w all t m v} (h : checks w all t) (hv : lookup m t = some v) :
    nodeOK w all m v := by
  induction t with
  | e => simp [lookup] at hv
  | N k z l r hl hr =>
    simp only [checks,Bool.and_eq_true] at h
    simp only [lookup] at hv
    split at hv
    · subst k; cases hv; exact h.1.1
    · split at hv
      · exact hl h.1.2 hv
      · exact hr h.2 hv

private theorem check_sound (n : ℕ) (t : Tab) (h : checks (3*n) t t) {m v}
    (hv : lookup m t = some v) : answer n m = v := by
  induction m using Nat.strong_induction_on generalizing v with
  | h m ih =>
    have hh := checked_lookup h hv
    by_cases hm : m = 0
    · subst m; rw [answer_zero]; symm; simpa [nodeOK] using hh
    let w := 3*n
    let r := lead m / w
    let c := lead m % w
    let branch (b : Bool) : Option ℕ :=
      if fits w m r c b then
        let k := m ^^^ tileBits w r c b
        if k < m then lookup k t else none
      else some 0
    have hm' : pivotOK w m r c ∧ Option.map₂ (· + ·) (branch false) (branch true) = some v := by
      simpa only [nodeOK,if_neg hm,Bool.and_eq_true,beq_iff_eq,branch,r,c,w] using hh
    have hb (b : Bool) (z : ℕ) (hz : branch b = some z) :
        (if fits w m r c b then answer n (m ^^^ tileBits w r c b) else 0) = z := by
      by_cases hf : fits w m r c b
      · by_cases hlt : m ^^^ tileBits w r c b < m
        · simpa [hf] using ih _ hlt (by simpa [branch,hf,hlt] using hz)
        · simp [branch,hf,hlt] at hz
      · simpa [branch,hf] using hz
    obtain ⟨hp,hs⟩ := hm'
    rw [answer_step hp]
    cases h0 : branch false <;> cases h1 : branch true <;> simp [h0,h1,Option.map₂] at hs
    rw [hb _ _ h0,hb _ _ h1,hs]

/- The balanced tree records each reachable residual board and its claimed count.
The kernel checks both recursive branches at every entry. -/
private def nodes0 : Tab :=
  (N 231847902890418499485696 0 (N 132226261520350065983488 1 (N 33121128984345499926528 1 (N 33056565380087516495872 1 (N 0 1 e e) e) (N 66242257968690999853056 1 (N 66113130760175032991744 1 e e) e)) (N 165605644921727499632640 0 (N 165282826900437582479360 0 (N 132484515937381999706112 1 e e) e) (N 231395957660612615471104 0 e e))) (N 297767342837819582185472 1 (N 297509088420787648462848 1 (N 264969031874763999412224 1 (N 264452523040700131966976 1 e e) e) (N 297638215629303615324160 1 (N 297573652025045631893504 1 e e) e)) (N 298025597254851515908096 1 (N 297961033650593532477440 0 (N 297831906442077565616128 0 e e) e) (N 298090160859109499338752 1 e e))))

private def nodes1 : Tab :=
  (N 595147304050091263787008 1 (N 561961611461487780429824 1 (N 463695805780836998971392 0 (N 462791915321225230942208 0 (N 331211289843454999265280 0 e e) e) (N 529938063749527998824448 1 (N 528905046081400263933952 1 e e) e)) (N 563059192733873498750976 1 (N 562994629129615515320320 1 (N 562026175065745763860480 1 e e) e) (N 595018176841575296925696 1 e e))) (N 596180321718218998677504 1 (N 595663812884155131232256 0 (N 595534685675639164370944 1 (N 595276431258607230648320 1 e e) e) (N 596051194509703031816192 1 (N 595922067301187064954880 0 e e) e)) (N 925583830642450461884416 0 (N 662422579686909998530560 0 (N 661131307601750329917440 0 e e) e) (N 927391611561673997942784 0 e e))))

private def nodes2 : Tab :=
  (N 1190294608100182527574016 1 (N 1123923222922975560859648 1 (N 1090931221147146027794432 1 (N 1090866657542888044363776 1 (N 1059876127499055997648896 1 e e) e) (N 1092997256483401497575424 1 (N 1092932692879143514144768 1 e e) e)) (N 1126118385467746997501952 1 (N 1125989258259231030640640 1 (N 1124052350131491527720960 1 e e) e) (N 1190036353683150593851392 1 e e))) (N 1192360643436437997355008 1 (N 1191327625768310262464512 0 (N 1191069371351278328741888 1 (N 1190552862517214461296640 1 e e) e) (N 1192102389019406063632384 1 (N 1191844134602374129909760 0 e e) e)) (N 1225481772420783497281536 0 (N 1223092919063238110347264 0 (N 1211291614542082424700928 1 e e) e) (N 1244348179922169941196800 1 e e))))

private def nodes3 : Tab :=
  (N 1355448307792104143192064 0 (N 1324845159373819997061120 0 (N 1289206049823413143339008 0 (N 1277533872510773424553984 1 (N 1277404745302257457692672 1 e e) e) (N 1322262615203500659834880 0 (N 1291724030389474497134592 0 e e) e)) (N 1355319180583588176330752 0 (N 1343776130479464424407040 1 (N 1343517876062432490684416 1 e e) e) (N 1355383744187846159761408 0 e e))) (N 1376574441442520007180288 0 (N 1357837161149649530126336 0 (N 1357708033941133563265024 0 (N 1355577435000620110053376 0 e e) e) (N 1357966288358165496987648 0 (N 1357901724753907513556992 0 e e) e)) (N 1443139517432500924186624 0 (N 1442687572202695040172032 0 (N 1376897259463809924333568 0 e e) e) (N 1475744137582782556667904 1 e e))))

private def nodes4 : Tab :=
  (N 1509317211796933940609024 1 (N 1508865266567128056594432 1 (N 1489934295461483629248512 0 (N 1488061950938002109759488 0 (N 1487545442103938242314240 0 e e) e) (N 1508800702962870073163776 1 (N 1490450804295547496693760 0 e e) e)) (N 1509123520984159990317056 0 (N 1509058957379902006886400 1 (N 1508929830171386040025088 1 e e) e) (N 1509252648192675957178368 0 e e))) (N 1740196660623482688634880 1 (N 1542502904385537423966208 0 (N 1541857268342957589659648 0 (N 1509381775401191924039680 1 e e) e) (N 1674987420322919423672320 0 (N 1674083529863307655643136 0 e e) e)) (N 1753030982812766109171712 0 (N 1751997965144638374281216 0 (N 1741229678291610423525376 1 e e) e) (N 1754386818502183761215488 0 e e))))

private def nodes5 : Tab :=
  (N 1807342809051785456517120 1 (N 1806438918592173688487936 1 (N 1774286243671697940021248 1 (N 1773317789607828188561408 1 (N 1773253226003570205130752 1 e e) e) (N 1806309791383657721626624 1 (N 1774350807275955923451904 1 e e) e)) (N 1806955427426237555933184 0 (N 1806826300217721589071872 1 (N 1806568045800689655349248 1 e e) e) (N 1807213681843269489655808 0 e e))) (N 1831127579691824709632000 0 (N 1818111095904813407272960 0 (N 1816937421813123637051392 1 (N 1807471936260301423378432 1 e e) e) (N 1828738726334279322697728 0 (N 1821662094139002495959040 0 e e) e)) (N 1851167661284900923768832 0 (N 1850058550797469136977920 1 (N 1849993987193211153547264 1 e e) e) (N 1854783223123347995885568 0 e e))))

private def nodes6 : Tab :=
  (N 1887904352107693495812096 0 (N 1884353353873504407126016 0 (N 1883179679781814636904448 1 (N 1883050552573298670043136 1 (N 1873714194228992423231488 0 e e) e) (N 1884288790269246423695360 0 (N 1884224226664988440264704 0 e e) e)) (N 1887775224899177528950784 0 (N 1886613080022533827198976 0 (N 1885515498750148108877824 0 e e) e) (N 1887839788503435512381440 0 e e))) (N 1949421937750505636757504 1 (N 1927908422474541872185344 0 (N 1897369837660515709485056 0 (N 1894851857094454355689472 0 e e) e) (N 1949163683333473703034880 1 (N 1930490966644861209411584 0 e e) e)) (N 1953888355659352561942528 0 (N 1950595611842195406979072 0 (N 1950337357425163473256448 0 e e) e) (N 1954146610076384495665152 0 e e))))

private def nodes7 : Tab :=
  (N 2048785324703542136537088 0 (N 1963547532024948725907456 0 (N 1961223242271661322403840 0 (N 1961094115063145355542528 0 (N 1961029551458887372111872 0 e e) e) (N 1963482968420690742476800 0 (N 1963353841212174775615488 0 e e) e)) (N 1982543066734851136684032 0 (N 1982220248713561219530752 0 (N 1963612095629206709338112 0 e e) e) (N 2048333379473736252522496 0 e e))) (N 2086114617179702627926016 0 (N 2082563618945513539239936 0 (N 2081906453687887636463616 1 (N 2081389944853823769018368 1 e e) e) (N 2083080127779577406685184 0 e e)) (N 2093707758209043322109952 0 (N 2093191249374979454664704 0 (N 2086631126013766495371264 0 e e) e) (N 2095580102732524841598976 0 e e))))

private def nodes8 : Tab :=
  (N 2119760325448644243226624 2 (N 2114898455463717169528832 0 (N 2114575637442427252375552 1 (N 2114511073838169268944896 1 (N 2114446510233911285514240 1 e e) e) (N 2114769328255201202667520 0 (N 2114704764650943219236864 1 e e) e)) (N 2115620184325601055735808 1 (N 2115027582672233136390144 1 (N 2114963019067975152959488 1 e e) e) (N 2119752254998111995297792 1 e e))) (N 2138683226103756422643712 0 (N 2131561629969799928872960 0 (N 2124484997774523102134272 0 (N 2120933999540334013448192 0 e e) e) (N 2136875445184532886585344 0 (N 2133950483327345315807232 0 e e) e)) (N 2148676749705688572231680 1 (N 2148148711656578636316672 0 (N 2147503075613998802010112 0 e e) e) (N 2148741313309946555662336 1 e e))))

private def nodes9 : Tab :=
  (N 2176537097864513029406720 0 (N 2152873383982457495224320 1 (N 2152227747939877660917760 0 (N 2151065603063233959165952 0 (N 2150484530624912108290048 0 e e) e) (N 2152816890828731759722496 2 (N 2152808820378199511793664 1 e e) e)) (N 2157606126758868602060800 0 (N 2153990564920421529944064 0 (N 2152881454432989743153152 2 e e) e) (N 2175245825779353360793600 0 e e))) (N 2186002583417335243079680 2 (N 2185865385758287028289536 1 (N 2181862442294292055588864 1 (N 2181733315085776088727552 1 e e) e) (N 2185994512966802995150848 1 (N 2185873456208819276218368 2 e e) e)) (N 2187176257509025013301248 0 (N 2187111693904767029870592 0 (N 2187047130300509046439936 0 e e) e) (N 2188338402385668715053056 0 e e))))

private def nodes10 : Tab :=
  (N 2251986586968994309210112 2 (N 2230731326110062478360576 0 (N 2190727255743214101987328 0 (N 2190662692138956118556672 0 (N 2190598128534698135126016 0 e e) e) (N 2200192741296036315660288 0 (N 2197674760729974961864704 0 e e) e)) (N 2248104700262983055441920 1 (N 2247846445845951121719296 1 (N 2233313870280381815586816 0 e e) e) (N 2251978516518462061281280 1 e e))) (N 2256969513711905101840384 0 (N 2253160261060684079431680 0 (N 2252244841386026242932736 2 (N 2252236770935493995003904 1 e e) e) (N 2256711259294873168117760 0 (N 2253418515477716013154304 0 e e) e)) (N 2263917018698665961717760 0 (N 2263852455094407978287104 0 (N 2263787891490149994856448 0 e e) e) (N 2264046145907181928579072 0 e e))))

private def nodes11 : Tab :=
  (N 2279729337134348867993600 0 (N 2271163706815872298385408 1 (N 2266434999264727315513344 0 (N 2266370435660469332082688 0 (N 2266305872056211348652032 0 e e) e) (N 2269101706704882952568832 1 (N 2267031636143361358823424 1 e e) e)) (N 2272345451358094316535808 0 (N 2271171777266404546314240 3 (N 2271167742041138422349824 1 e e) e) (N 2275896449592283405221888 0 e e))) (N 2282973081787560231960576 0 (N 2281225829247328555368448 0 (N 2280903011226038638215168 0 (N 2280633227593960636022784 0 e e) e) (N 2282969046562294107996160 0 (N 2281806901685650406244352 0 e e) e)) (N 2285035081898549577777152 0 (N 2284454009460227726901248 0 (N 2283291864583584025149440 0 e e) e) (N 2285043152349081825705984 0 e e))))

private def nodes12 : Tab :=
  (N 2302158272084970469064704 1 (N 2299560163474338939404288 0 (N 2288286897002293189672960 0 (N 2285365970370371742859264 0 (N 2285361935145105618894848 0 e e) e) (N 2298914527431759105097728 0 (N 2290094677921516725731328 0 e e) e)) (N 2300733837566028709625856 0 (N 2300152765127706858749952 1 (N 2300088201523448875319296 1 e e) e) (N 2301895982442672411377664 0 e e))) (N 2304228342646492062810112 3 (N 2303639199757637964005376 0 (N 2302477054880994262253568 0 (N 2302222835689228452495360 1 e e) e) (N 2304224307421225938845696 1 (N 2304220272195959814881280 1 e e) e)) (N 2304292906250750046240768 3 (N 2304288871025483922276352 1 (N 2304284835800217798311936 1 e e) e) (N 2305402016738181833031680 0 e e))))

private def nodes13 : Tab :=
  (N 2337410000009829422202880 1 (N 2335343964673573952421888 1 (N 2333144766903536391815168 1 (N 2327948549682273332494336 0 (N 2326657277597113663881216 0 e e) e) (N 2335214837465057985560576 1 (N 2333273894112052358676480 1 e e) e)) (N 2337284908026579579305984 3 (N 2337280872801313455341568 1 (N 2337276837576047331377152 1 e e) e) (N 2337405964784563298238464 1 e e))) (N 2340847435475814736461824 0 (N 2338523145722527332958208 0 (N 2338458582118269349527552 0 (N 2337414035235095546167296 3 e e) e) (N 2339749854203429018140672 0 (N 2338587709326785316388864 0 e e) e)) (N 2342138707560974405074944 0 (N 2342074143956716421644288 0 (N 2342009580352458438213632 0 e e) e) (N 2342737362052241510367232 1 e e))))

private def nodes14 : Tab :=
  (N 2349086212547735264952320 0 (N 2347016141986213671206912 0 (N 2346873467950018573893632 1 (N 2346869432724752449929216 1 (N 2345842467894523900985344 1 e e) e) (N 2346877503175284697858048 4 (N 2346875485562651635875840 1 e e) e)) (N 2348051177266974468079616 0 (N 2348049159654341406097408 0 (N 2347468087216019555221504 0 e e) e) (N 2349082177322469140987904 0 e e))) (N 2351602175501163556765696 0 (N 2351148212658724610768896 0 (N 2350567140220402759892992 0 (N 2349534122552275025002496 0 e e) e) (N 2351600157888530494783488 0 (N 2351156283109256858697728 0 e e) e)) (N 2355435063043229019537408 0 (N 2351608228339062742712320 0 (N 2351604193113796618747904 0 e e) e) (N 2356338953502840787566592 0 e e))))

private def nodes15 : Tab :=
  (N 2360748878257961977249792 0 (N 2358678807696440383504384 0 (N 2357643772415679586631680 0 (N 2357512627594530557788160 0 (N 2356931555156208706912256 0 e e) e) (N 2358676790083807321522176 0 (N 2358674772471174259539968 0 e e) e)) (N 2360159735369107878445056 0 (N 2360032625773224973565952 0 (N 2358997590492464176693248 0 e e) e) (N 2360740807807429729320960 0 e e))) (N 2363992622911173341216768 0 (N 2361067661053985770438656 0 (N 2361065643441352708456448 0 (N 2361063625828719646474240 0 e e) e) (N 2361071696279251894403072 0 e e)) (N 2375265889383219090948096 0 (N 2374620253340639256641536 0 (N 2365800403830396877275136 0 e e) e) (N 2375793927432329026863104 1 e e))))

private def nodes16 : Tab :=
  (N 2379932050942739152371712 1 (N 2378899033274611417481216 1 (N 2377863997993850620608512 1 (N 2377601708351552562921472 0 (N 2376439563474908861169664 0 e e) e) (N 2378182780789874413797376 0 (N 2377928561598108604039168 1 e e) e)) (N 2379925998104839966425088 1 (N 2379344925666518115549184 0 (N 2378963596878869400911872 1 e e) e) (N 2379930033330106090389504 1 e e))) (N 2380072707366301187702784 1 (N 2379994596934364073820160 1 (N 2379990561709097949855744 1 (N 2379934068555372214353920 4 e e) e) (N 2379998632159630197784576 4 (N 2379996614546997135802368 1 e e) e)) (N 2381105725034428922593280 1 (N 2380590225006681586139136 2 (N 2380589216200365055148032 1 e e) e) (N 2381107742647061984575488 1 e e))))

private def nodes17 : Tab :=
  (N 2384725322098142118674432 1 (N 2384204778038812127264768 1 (N 2382660295568203179884544 1 (N 2382655251536620524929024 0 (N 2382142777927822781448192 1 e e) e) (N 2383695330848963976757248 1 (N 2383688269204748259819520 0 e e) e)) (N 2384722295679192525701120 2 (N 2384721286872875994710016 1 (N 2384212848489344375193600 2 e e) e) (N 2384723304485509056692224 1 e e))) (N 2385320950170459630993408 0 (N 2384729357323408242638848 2 (N 2384728348517091711647744 1 (N 2384726330904458649665536 1 e e) e) (N 2384869004940653746978816 0 (N 2384730366129724773629952 6 e e) e)) (N 2385903031415098012860416 0 (N 2385902022608781481869312 0 (N 2385386522581034145415168 0 e e) e) (N 2385904040221414543851520 0 e e))))

private def nodes18 : Tab :=
  (N 2389461091293502818484224 0 (N 2389009146063696934469632 0 (N 2388420003174842835664896 0 (N 2387386985506715100774400 0 (N 2386939075502175340724224 0 e e) e) (N 2389001075613164686540800 0 (N 2388937520815223234101248 0 e e) e)) (N 2389455038455603632537600 0 (N 2389454029649287101546496 0 (N 2389453020842970570555392 0 e e) e) (N 2389457056068236694519808 0 e e))) (N 2395496635370119662403584 0 (N 2394461600089358865530880 0 (N 2394191816457280863338496 0 (N 2393287925997669095309312 0 e e) e) (N 2395365490548970633560064 0 (N 2394784418110648782684160 0 e e) e)) (N 2396529653038247397294080 0 (N 2396527635425614335311872 0 (N 2396014153010500060839936 0 e e) e) (N 2396530661844563928285184 0 e e))))

private def nodes19 : Tab :=
  (N 2398924559233691970174976 0 (N 2398601741212402053021696 0 (N 2398012598323547954216960 0 (N 2397885488727665049337856 0 (N 2396850453446904252465152 0 e e) e) (N 2398593670761869805092864 0 (N 2398403006368045447774208 0 e e) e)) (N 2398919515202109315219456 0 (N 2398918506395792784228352 0 (N 2398916488783159722246144 0 e e) e) (N 2398920524008425846210560 0 e e))) (N 2400032156511648960479232 1 (N 2399515647677585093033984 1 (N 2399257897663711424806912 1 (N 2398999138843521225588736 1 e e) e) (N 2399516656483901624025088 3 (N 2399516152080743358529536 1 e e) e)) (N 2401069209405042819334144 1 (N 2401065174179776695369728 1 (N 2400034174124282022461440 1 e e) e) (N 2401327968225233018552320 1 e e))))

private def nodes20 : Tab :=
  (N 2403135749144456554610688 0 (N 2402363003505993815425024 1 (N 2401844477059296885997568 1 (N 2401586727045423217770496 2 (N 2401586222642264952274944 1 e e) e) (N 2402360985893360753442816 1 (N 2401845485865613416988672 1 e e) e)) (N 2402621762326184014643200 1 (N 2402619240310392687165440 0 (N 2402614700681968297705472 0 e e) e) (N 2403131209516032165150720 1 e e))) (N 2403648222753254298091520 1 (N 2403394003561488488333312 1 (N 2403389968336222364368896 1 (N 2403139279966564413079552 2 e e) e) (N 2403647718350096032595968 1 (N 2403398038786754612297728 3 e e) e)) (N 2403651753575362156560384 1 (N 2403649735962729094578176 1 (N 2403648727156412563587072 3 e e) e) (N 2403652257978520422055936 1 e e))))

private def nodes21 : Tab :=
  (N 2404828454086001519755264 0 (N 2403656797606944811515904 9 (N 2403654779994311749533696 1 (N 2403654275591153484038144 1 (N 2403653266784836953047040 1 e e) e) (N 2403656293203786546020352 3 (N 2403655788800628280524800 2 e e) e)) (N 2404312954058254183301120 0 (N 2404247381647679668879360 0 (N 2403795436417873784864768 0 e e) e) (N 2404571712878444382519296 0 e e))) (N 2406313416983935138660352 0 (N 2404830471698634581737472 0 (N 2404829967295476316241920 0 (N 2404829462892318050746368 0 e e) e) (N 2405865506979395378610176 0 (N 2405861471754129254645760 0 e e) e)) (N 2407927507090384724426752 0 (N 2407863952292443271987200 0 (N 2407346434652062873550848 0 e e) e) (N 2407935577540916972355584 0 e e))))

private def nodes22 : Tab :=
  (N 2408979367819353377472512 1 (N 2408387522770722856370176 0 (N 2408380965529665404928000 0 (N 2408380461126507139432448 0 (N 2408379452320190608441344 0 e e) e) (N 2408383487545456732405760 0 (N 2408381469932823670423552 0 e e) e)) (N 2408850492812416543358976 1 (N 2408721113402321443749888 1 (N 2408462354582131244531712 1 e e) e) (N 2408978863416195111976960 1 e e))) (N 2410532425143652838277120 1 (N 2409495372250258979422208 1 (N 2408979872222511642968064 4 (N 2408979620020932510220288 1 e e) e) (N 2410528389918386714312704 1 (N 2409497389862892041404416 1 e e) e)) (N 2411044898752450581757952 0 (N 2410920563373938137104384 1 (N 2410791183963843037495296 1 e e) e) (N 2411049438380874971217920 1 e e))))

private def nodes23 : Tab :=
  (N 2412213853071730867699712 1 (N 2411955598654698933977088 1 (N 2411308701604223435931648 1 (N 2411307692797906904940544 1 (N 2411049942784033236713472 3 e e) e) (N 2411826219244603834368000 1 (N 2411824201631970772385792 1 e e) e)) (N 2412084725863214900838400 1 (N 2412082456049002706108416 0 (N 2412077916420578316648448 0 e e) e) (N 2412084978064794033586176 2 e e))) (N 2412598964883066573553664 0 (N 2412473116295079332413440 1 (N 2412472107488762801422336 1 (N 2412214357474889133195264 1 e e) e) (N 2412594425254642184093696 1 e e)) (N 2412853184074832383311872 1 (N 2412602495705174432022528 2 (N 2412601234697278768283648 0 e e) e) (N 2412857219300098507276288 1 e e))))

private def nodes24 : Tab :=
  (N 2413114969313972175503360 1 (N 2413110934088706051538944 1 (N 2412986598710193606885376 1 (N 2412982563484927482920960 1 (N 2412861254525364631240704 3 e e) e) (N 2412990633935459730849792 4 (N 2412988616322826668867584 1 e e) e)) (N 2413111942895022582530048 4 (N 2413111690693443449782272 1 (N 2413111438491864317034496 1 e e) e) (N 2413112951701339113521152 1 e e))) (N 2413117743531342635728896 1 (N 2413115978120288706494464 3 (N 2413115725918709573746688 1 (N 2413115473717130440998912 1 e e) e) (N 2413117491329763502981120 1 (N 2413116482523446971990016 1 e e) e)) (N 2413118752337659166720000 1 (N 2413118247934500901224448 1 (N 2413117995732921768476672 2 e e) e) (N 2413119004539238299467776 2 e e))))

private def nodes25 : Tab :=
  (N 2413452721271626453221376 1 (N 2413258399954904671059968 1 (N 2413129272746388704198656 1 (N 2413120013345554830458880 13 (N 2413119761143975697711104 4 e e) e) (N 2413193962451436254003200 2 (N 2413193836350646687629312 1 e e) e)) (N 2413388031566578903416832 1 (N 2413387527163420637921280 1 (N 2413258652156483803807744 1 e e) e) (N 2413452090767678621351936 0 e e))) (N 2413710471285500121448448 2 (N 2413645781580452571643904 1 (N 2413582100681721552830464 1 (N 2413581217976194588213248 0 e e) e) (N 2413710345184710555074560 1 (N 2413646790386769102635008 2 e e) e)) (N 2413710975688658386944000 1 (N 2413710849587868820570112 1 (N 2413710597386289687822336 1 e e) e) (N 2413711227890237519691776 1 e e))))

private def nodes26 : Tab :=
  (N 2414228997732197050875904 2 (N 2414162290414516439089152 1 (N 2413776169796864202244096 0 (N 2413774908788968538505216 0 (N 2413711480091816652439552 6 e e) e) (N 2414034928617054401462272 0 (N 2414033163206000472227840 0 e e) e)) (N 2414226980119563988893696 2 (N 2414226854018774422519808 1 (N 2414164308027149501071360 1 e e) e) (N 2414228871631407484502016 1 e e))) (N 2414293183034086335184896 0 (N 2414291922026190671446016 1 (N 2414291669824611538698240 1 (N 2414291417623032405950464 1 e e) e) (N 2414292678630928069689344 0 (N 2414292426429348936941568 1 e e) e)) (N 2414420544831548372811776 0 (N 2414293687437244600680448 1 (N 2414293435235665467932672 1 e e) e) (N 2414423066847339700289536 0 e e))))

private def nodes27 : Tab :=
  (N 2415328722718005397553152 1 (N 2415263906912168281374720 1 (N 2415199343307910297944064 1 (N 2415195308082644173979648 1 (N 2414940584487720098725888 0 e e) e) (N 2415259997787691723784192 2 (N 2415259871686902157410304 1 e e) e)) (N 2415324687492739273588736 1 (N 2415324435291160140840960 1 (N 2415264033012957847748608 2 e e) e) (N 2415328470516426264805376 1 e e))) (N 2415456084515467435180032 0 (N 2415454571305992638693376 1 (N 2415454066902834373197824 1 (N 2415453562499676107702272 1 e e) e) (N 2415455580112309169684480 1 e e)) (N 2415458102128100497162240 1 (N 2415457597724942231666688 1 (N 2415457093321783966171136 0 e e) e) (N 2415495076681041208934400 1 e e))))

private def nodes28 : Tab :=
  (N 2415753835501231408152576 1 (N 2415647253312450057994240 0 (N 2415559766386088758738944 2 (N 2415559640285299192365056 1 (N 2415522791833148046966784 1 e e) e) (N 2415624456091136308543488 1 (N 2415624203889557175795712 1 e e) e)) (N 2415716860948290696380416 1 (N 2415711816916708041424896 0 (N 2415652171243243146575872 1 e e) e) (N 2415753331098073142657024 1 e e))) (N 2415781298451759113437184 1 (N 2415776632722545157603328 0 (N 2415776506621755591229440 0 (N 2415776380520966024855552 0 e e) e) (N 2415781046250179980689408 1 (N 2415776884924124290351104 0 e e) e)) (N 2415817894702331126087680 0 (N 2415781550653338246184960 4 (N 2415781424552548679811072 1 e e) e) (N 2415818525206278957957120 1 e e))))

private def nodes29 : Tab :=
  (N 2416076653522521325305856 1 (N 2416039300667211914412032 1 (N 2416012594321421607370752 2 (N 2416011585515105076379648 1 (N 2415947904616374057566208 1 e e) e) (N 2416035643744314489569280 0 (N 2416034634937997958578176 0 e e) e)) (N 2416076275220152626184192 2 (N 2416076149119363059810304 1 (N 2416040309473528445403136 1 e e) e) (N 2416076401320942192558080 1 e e))) (N 2416141973731516706979840 0 (N 2416077157925679590801408 2 (N 2416077031824890024427520 1 (N 2416076779623310891679744 1 e e) e) (N 2416140712723621043240960 0 (N 2416077284026469157175296 6 e e) e)) (N 2416528094349168943824896 1 (N 2416400732551706906198016 0 (N 2416398967140652976963584 0 e e) e) (N 2416530111961802005807104 1 e e))))

private def nodes30 : Tab :=
  (N 2416658230364001441677312 1 (N 2416594675566059989237760 1 (N 2416557827113908843839488 1 (N 2416555809501275781857280 1 (N 2416553161384694888005632 0 e e) e) (N 2416592784054216493629440 2 (N 2416592657953426927255552 1 e e) e)) (N 2416657473759264043433984 1 (N 2416657221557684910686208 1 (N 2416594801666849555611648 2 e e) e) (N 2416657725960843176181760 1 e e))) (N 2416680270980577792884736 0 (N 2416659239170317972668416 1 (N 2416658986968738839920640 0 (N 2416658482565580574425088 0 e e) e) (N 2416677978648367461302272 1 (N 2416659491371897105416192 1 e e) e)) (N 2416705693800474299334656 1 (N 2416701028071260343500800 0 (N 2416687206524003943448576 1 e e) e) (N 2416742542252625444732928 1 e e))))

private def nodes31 : Tab :=
  (N 2416814063918307715579904 0 (N 2416807358058462560911360 1 (N 2416786348766200877547520 0 (N 2416751896229051493253120 1 (N 2416744834584835776315392 0 e e) e) (N 2416807105856883428163584 1 (N 2416788870781992205025280 0 e e) e)) (N 2416809650390672892493824 0 (N 2416809524289883326119936 0 (N 2416809398189093759746048 0 e e) e) (N 2416811920204885087223808 0 e e))) (N 2416835073210569398943744 1 (N 2416816585934099043057664 3 (N 2416816459833309476683776 1 (N 2416816333732519910309888 1 e e) e) (N 2416830155279776310362112 0 e e)) (N 2416936233065399395024896 1 (N 2416899762915616948748288 1 (N 2416894718884034293792768 0 e e) e) (N 2416936737468557660520448 1 e e))))

private def nodes32 : Tab :=
  (N 2416964452620664498552832 4 (N 2416959534689871409971200 0 (N 2416945965344194142666752 1 (N 2416945460941035877171200 1 (N 2416939029800767992102912 0 e e) e) (N 2416959408589081843597312 0 (N 2416959282488292277223424 0 e e) e)) (N 2416964200419085365805056 1 (N 2416963948217506233057280 1 (N 2416959786891450542718976 0 e e) e) (N 2416964326519874932178944 1 e e))) (N 2417195496288747859738624 2 (N 2417129923878173345316864 0 (N 2417001427173605210324992 1 (N 2417000796669657378455552 0 e e) e) (N 2417194487482431328747520 1 (N 2417130806583700309934080 1 e e) e)) (N 2417203715358067810893824 1 (N 2417197788620958191321088 0 (N 2417196779814641660329984 0 e e) e) (N 2417204724164384341884928 1 e e))))

private def nodes33 : Tab :=
  (N 2417260185993795409543168 6 (N 2417259303288268444925952 1 (N 2417223211440854697771008 1 (N 2417222202634538166779904 1 (N 2417218545711640741937152 0 e e) e) (N 2417259177187478878552064 2 (N 2417259051086689312178176 1 e e) e)) (N 2417259933792216276795392 1 (N 2417259681590637144047616 1 (N 2417259555489847577673728 1 e e) e) (N 2417260059893005843169280 2 e e))) (N 2417292479054923469684736 0 (N 2417269429632030587486208 3 (N 2417269413869431891689472 2 (N 2417261343418899643760640 1 e e) e) (N 2417278657507667069632512 1 (N 2417271721964240919068672 0 e e) e)) (N 2417306388422372603461632 0 (N 2417302857600264744992768 0 (N 2417297144784137425518592 1 e e) e) (N 2417323614690947295608832 0 e e))))

private def nodes34 : Tab :=
  (N 2417336285568498902499328 0 (N 2417332842566583777755136 0 (N 2417327168031053290930176 0 (N 2417326033123947193565184 2 (N 2417325907023157627191296 1 e e) e) (N 2417330572752371583025152 0 (N 2417329437845265485660160 0 e e) e)) (N 2417334103574479441494016 4 (N 2417333993236288570916864 3 (N 2417333977473689875120128 2 e e) e) (N 2417334119337078137290752 6 e e))) (N 2417398541077947858550784 2 (N 2417380321765655331209216 0 (N 2417377799749864003731456 0 (N 2417343347212714619437056 1 e e) e) (N 2417390722828994743369728 1 (N 2417390470627415610621952 1 e e) e)) (N 2417398809042125687095296 3 (N 2417398793279526991298560 2 (N 2417398556840546554347520 3 e e) e) (N 2417400849172756885929984 0 e e))))

private def nodes35 : Tab :=
  (N 2417519597835931577483264 1 (N 2417408036917762169241600 3 (N 2417405514901970841763840 0 (N 2417403371188548213407744 0 (N 2417401101374336018677760 0 e e) e) (N 2417407910816972602867712 1 (N 2417407784716183036493824 1 e e) e)) (N 2417486169867697419976704 0 (N 2417426524194232525127680 1 (N 2417421606263439436546048 0 e e) e) (N 2417491213899280074932224 1 e e))) (N 2417529976381272852791296 0 (N 2417527684049062521208832 3 (N 2417527668286463825412096 2 (N 2417520102239089842978816 1 e e) e) (N 2417528188452220786704384 3 (N 2417528172689622090907648 2 e e) e)) (N 2417537416327857268850688 1 (N 2417536911924699003355136 1 (N 2417530480784431118286848 0 e e) e) (N 2417550733471955403407360 0 e e))))

private def nodes36 : Tab :=
  (N 2417565155123862150578176 4 (N 2417555903604327624736768 4 (N 2417555399201169359241216 1 (N 2417551237875113668902912 0 (N 2417550985673534536155136 0 e e) e) (N 2417555777503538058362880 1 (N 2417555651402748491988992 1 e e) e)) (N 2417565139361263454781440 2 (N 2417561112017296678715392 1 (N 2417557068910731206852608 1 e e) e) (N 2417565147242562802679808 1 e e))) (N 2417584791944137392783360 1 (N 2417581869107979229331456 0 (N 2417574382999498632724480 1 (N 2417567447456072482160640 0 e e) e) (N 2417584161440189560913920 0 (N 2417583634519033158565888 0 e e) e)) (N 2417588204546755032776704 0 (N 2417588196665455684878336 0 (N 2417585926851243490148352 0 e e) e) (N 2417588827169403516747776 1 e e))))

private def nodes37 : Tab :=
  (N 2417621758615778756657152 2 (N 2417598583092096308084736 0 (N 2417592862394669640712192 3 (N 2417592247653320504639488 0 (N 2417592231890721808842752 0 e e) e) (N 2417592878157268336508928 4 (N 2417592870275968988610560 4 e e) e)) (N 2417620601190674522439680 0 (N 2417619340182778858700800 0 (N 2417602113914204166553600 0 e e) e) (N 2417621632514989190283264 1 e e))) (N 2417628568058415340847104 0 (N 2417625675621554662146048 1 (N 2417625163337097048752128 0 (N 2417622893522884854022144 0 e e) e) (N 2417626298244203146117120 0 (N 2417625801722344228519936 2 e e) e)) (N 2417629718728120134008832 4 (N 2417629710846820786110464 1 (N 2417629702965521438212096 2 e e) e) (N 2417629829066311004585984 4 e e))))

private def nodes38 : Tab :=
  (N 2417694274451078769541120 1 (N 2417686196119247173713920 1 (N 2417639072704546182529024 1 (N 2417632011060330465591296 0 (N 2417629844828909700382720 8 e e) e) (N 2417676047257486894301184 0 (N 2417673525241695566823424 0 e e) e)) (N 2417690491427391778324480 1 (N 2417690239225812645576704 1 (N 2417686448320826306461696 1 e e) e) (N 2417694266569779421642752 2 e e))) (N 2417696700765378015395840 0 (N 2417694526652657902288896 1 (N 2417694518771358554390528 2 (N 2417694282332378117439488 4 e e) e) (N 2417696574664588449021952 0 (N 2417694534533957250187264 4 e e) e)) (N 2417701240393802404855808 0 (N 2417699096680379776499712 0 (N 2417696826866167581769728 0 e e) e) (N 2417703510208014599585792 1 e e))))

private def nodes39 : Tab :=
  (N 2417715306261338589757440 0 (N 2417713009988478584225792 1 (N 2417708974763212460261376 1 (N 2417704931656646988398592 1 (N 2417703762409593732333568 3 e e) e) (N 2417713002107179236327424 2 (N 2417710996316495196192768 1 e e) e)) (N 2417713288648705527775232 0 (N 2417713017869777932124160 5 (N 2417713013929128258174976 1 e e) e) (N 2417714171354232492392448 1 e e))) (N 2417720224192131678339072 1 (N 2417717331755270999638016 0 (N 2417717323873971651739648 0 (N 2417715310201988263706624 0 e e) e) (N 2417718206579498616356864 1 e e)) (N 2417722241804764740321280 4 (N 2417721374861836471500800 0 (N 2417721359099237775704064 0 e e) e) (N 2417722245745414414270464 5 e e))))

private def nodes40 : Tab :=
  (N 2417736689915319298293760 1 (N 2417733789597159271694336 0 (N 2417731497264948940111872 0 (N 2417729731853895010877440 0 (N 2417722257567363436118016 5 e e) e) (N 2417732654690053174329344 1 (N 2417732024186105342459904 0 e e) e)) (N 2417736063352021140373504 0 (N 2417736059411371466424320 0 (N 2417734045739388078391296 0 e e) e) (N 2417736067292670814322688 0 e e))) (N 2417740729081235096207360 1 (N 2417740094636637590388736 0 (N 2417738959729531493023744 0 (N 2417738711468602034225152 1 e e) e) (N 2417740725140585422258176 3 (N 2417740110399236286185472 0 e e) e)) (N 2417746445838012089630720 0 (N 2417740740903184118054912 4 (N 2417740733021884770156544 5 e e) e) (N 2417749976660119948099584 0 e e))))

private def nodes41 : Tab :=
  (N 2417776430804331122393088 0 (N 2417773538367470443692032 1 (N 2417769621361694538203136 2 (N 2417769495260904971829248 1 (N 2417768463936590303985664 0 e e) e) (N 2417773026083012830298112 0 (N 2417770756268800635568128 0 e e) e)) (N 2417775559920753179623424 1 (N 2417774160990118927663104 0 (N 2417773664468260010065920 2 e e) e) (N 2417775686021542745997312 2 e e))) (N 2417777699693526134030336 2 (N 2417777577533386241605632 1 (N 2417777573592736567656448 1 (N 2417777565711437219758080 2 e e) e) (N 2417777691812226786131968 4 (N 2417777581474035915554816 5 e e) e)) (N 2417777852252963511205888 1 (N 2417777707574825481928704 10 (N 2417777703634175807979520 2 e e) e) (N 2417778861059280042196992 2 e e))))

private def nodes42 : Tab :=
  (N 2417786931509812290125824 6 (N 2417782906136170351034368 1 (N 2417781887478229635170304 1 (N 2417779873806246247137280 1 (N 2417779869865596573188096 1 e e) e) (N 2417782896284546166161408 1 (N 2417781895359528983068672 1 e e) e)) (N 2417785922703495759134720 2 (N 2417784927689453086965760 1 (N 2417784913897179228143616 1 e e) e) (N 2417785938466094454931456 3 e e))) (N 2417786947272410985922560 8 (N 2417786939391111638024192 7 (N 2417786935450461964075008 7 (N 2417786933480137127100416 8 e e) e) (N 2417786945302086148947968 1 (N 2417786941361436474998784 1 e e) e)) (N 2417788102727190383165440 1 (N 2417787220021663418548224 0 (N 2417786949242735822897152 13 e e) e) (N 2417788230798304786513920 0 e e))))

private def nodes43 : Tab :=
  (N 2417796175148047468068864 1 (N 2417794155565089569112064 1 (N 2417791255246929542512640 0 (N 2417789241574946154479616 0 (N 2417789239604621317505024 0 e e) e) (N 2417792137952456507129856 1 (N 2417791263128228890411008 0 e e) e)) (N 2417795306234794362273792 0 (N 2417795290472195666477056 0 (N 2417795166341730937077760 1 e e) e) (N 2417796173177722631094272 4 e e))) (N 2417805428637906830884864 0 (N 2417796188940321326891008 5 (N 2417796181059021978992640 5 (N 2417796177118372305043456 6 e e) e) (N 2417803663226852901650432 0 e e)) (N 2417807720970117162467328 0 (N 2417806586063011065102336 1 (N 2417805955559063233232896 0 e e) e) (N 2417807977112345969164288 0 e e))))

private def nodes44 : Tab :=
  (N 2417814656513543313031168 3 (N 2417812642841559924998144 1 (N 2417809996695303868121088 0 (N 2417809994724979031146496 0 (N 2417809990784329357197312 0 e e) e) (N 2417810621288277189066752 1 (N 2417809998665628705095680 0 e e) e)) (N 2417814026009595481161728 0 (N 2417813653618201292963840 1 (N 2417812891102489383796736 0 e e) e) (N 2417814041772194176958464 0 e e))) (N 2417815323327763140575232 1 (N 2417814664394842660929536 6 (N 2417814662424517823954944 1 (N 2417814660454192986980352 1 e e) e) (N 2417814817939442456592384 1 (N 2417814672276142008827904 4 e e) e)) (N 2417815828716083824558080 4 (N 2417815827730921406070784 1 (N 2417815826745758987583488 2 e e) e) (N 2417816835552075518574592 1 e e))))

private def nodes45 : Tab :=
  (N 2417821879583658173530112 1 (N 2417819871822649296420864 2 (N 2417819366434328612438016 1 (N 2417818861046007928455168 1 (N 2417818853164708580556800 1 e e) e) (N 2417819870837486877933568 1 (N 2417819861971025111547904 1 e e) e)) (N 2417821384046961674420224 1 (N 2417820377210969980403712 1 (N 2417820375240645143429120 1 e e) e) (N 2417821387987611348369408 1 e e))) (N 2417823393778295388504064 2 (N 2417822888389974704521216 2 (N 2417821893375932032352256 1 (N 2417821888450119939915776 0 e e) e) (N 2417822904152573400317952 3 (N 2417822897256436470906880 0 e e) e)) (N 2417823897196291235512320 6 (N 2417823409540894084300800 4 (N 2417823401659594736402432 1 e e) e) (N 2417823898181453653999616 2 e e))))

private def nodes46 : Tab :=
  (N 2417824185708142363934720 0 (N 2417823910003402675847168 1 (N 2417823906062753001897984 1 (N 2417823905077590583410688 7 (N 2417823901136940909461504 7 e e) e) (N 2417823908033077838872576 1 (N 2417823907047915420385280 2 e e) e)) (N 2417823913944052349796352 4 (N 2417823912958889931309056 8 (N 2417823910988565094334464 1 e e) e) (N 2417823914929214768283648 17 e e))) (N 2417826206276262681378816 0 (N 2417825701873104415883264 0 (N 2417825196484783731900416 0 (N 2417825068413669328551936 1 e e) e) (N 2417826205291100262891520 0 (N 2417826203320775425916928 0 e e) e)) (N 2417828228814707835797504 0 (N 2417828220933408487899136 0 (N 2417826207261425099866112 0 e e) e) (N 2417829103638935452516352 1 e e))))

private def nodes47 : Tab :=
  (N 2417833300782681929285632 1 (N 2417833140834526413455360 1 (N 2417832271921273307660288 0 (N 2417832256158674611863552 0 (N 2417832132028209882464256 1 e e) e) (N 2417833138864201576480768 4 (N 2417832637416530566447104 1 e e) e)) (N 2417833146745500924379136 5 (N 2417833142804851250429952 7 (N 2417833141819688831942656 1 e e) e) (N 2417833154626800272277504 5 e e))) (N 2417834311066742088007680 1 (N 2417834309588998460276736 2 (N 2417834058865162955259904 1 (N 2417833806171002613268480 1 e e) e) (N 2417834310574160878764032 1 e e)) (N 2417835322335964665217024 1 (N 2417835318395314991267840 1 (N 2417834311559323297251328 5 e e) e) (N 2417837336007948053250048 1 e e))))

private def nodes48 : Tab :=
  (N 2417840371293359412609024 0 (N 2417838354665888769114112 3 (N 2417838344814264584241152 1 (N 2417838101971728427122688 1 (N 2417837849277568085131264 1 e e) e) (N 2417838354173307559870464 1 (N 2417838353680726350626816 1 e e) e)) (N 2417840123525011163054080 1 (N 2417839870830850821062656 1 (N 2417838860054209453096960 1 e e) e) (N 2417840362426897646223360 1 e e))) (N 2417841134301652531019776 1 (N 2417840627928169428549632 1 (N 2417840376219171505045504 2 (N 2417840375726590295801856 1 e e) e) (N 2417841132331327694045184 1 (N 2417840628913331847036928 1 e e) e)) (N 2417841384532906826792960 0 (N 2417841380099675943600128 0 (N 2417841371233214177214464 2 e e) e) (N 2417841386995812873011200 3 e e))))

private def nodes49 : Tab :=
  (N 2417842382009855545180160 12 (N 2417842141137644225036288 1 (N 2417841892384133556994048 4 (N 2417841888936065092288512 0 (N 2417841884502834209095680 1 e e) e) (N 2417842137196994551087104 1 (N 2417842129315695203188736 2 e e) e)) (N 2417842381024693126692864 2 (N 2417842380039530708205568 6 (N 2417842145078293898985472 5 e e) e) (N 2417842381517274335936512 2 e e))) (N 2417842390876317311565824 1 (N 2417842388905992474591232 1 (N 2417842387920830056103936 7 (N 2417842383980180382154752 7 e e) e) (N 2417842389891154893078528 3 (N 2417842389398573683834880 1 e e) e)) (N 2417842393831804567027712 2 (N 2417842393339223357784064 1 (N 2417842392846642148540416 1 e e) e) (N 2417842394324385776271360 1 e e))))

private def nodes50 : Tab :=
  (N 2417842921245542178619392 1 (N 2417842541958011061010432 2 (N 2417842397279873031733248 5 (N 2417842396787291822489600 4 (N 2417842395802129404002304 8 e e) e) (N 2417842415857221494636544 1 (N 2417842397772454240976896 22 e e) e)) (N 2417842668551381836627968 1 (N 2417842668058800627384320 1 (N 2417842542204301665632256 3 e e) e) (N 2417842920260379760132096 1 e e))) (N 2417843426633862862602240 3 (N 2417843298562748459253760 1 (N 2417843047592622349615104 1 (N 2417843046361169326505984 1 e e) e) (N 2417843424663538025627648 2 (N 2417843300286782691606528 1 e e) e)) (N 2417843551256908801245184 7 (N 2417843551010618196623360 8 (N 2417843550764327592001536 6 e e) e) (N 2417843551749490010488832 7 e e))))

private def nodes51 : Tab :=
  (N 2417844559816934727614464 3 (N 2417844181268275423870976 0 (N 2417843552980943033597952 13 (N 2417843552734652428976128 8 (N 2417843552488361824354304 1 e e) e) (N 2417843679328023204593664 0 (N 2417843676865117158375424 0 e e) e)) (N 2417844437410504230567936 1 (N 2417844433469854556618752 1 (N 2417844184716343888576512 0 e e) e) (N 2417844559570644122992640 2 e e))) (N 2417844687641758526341120 1 (N 2417844685671433689366528 1 (N 2417844563757584401563648 3 (N 2417844563511293796941824 2 e e) e) (N 2417844686656596107853824 1 (N 2417844686164014898610176 1 e e) e)) (N 2417844689612083363315712 1 (N 2417844689119502154072064 0 (N 2417844688134339735584768 0 e e) e) (N 2417844690104664572559360 1 e e))))

private def nodes52 : Tab :=
  (N 2417846703776647960592384 1 (N 2417846577183277184974848 2 (N 2417845953575466282516480 0 (N 2417845946679329353105408 0 (N 2417844942798824914550784 0 e e) e) (N 2417846458963786966499328 1 (N 2417846451082487618600960 1 e e) e)) (N 2417846585310867137495040 3 (N 2417846585064576532873216 2 (N 2417846577429567789596672 3 e e) e) (N 2417846703284066751348736 1 e e))) (N 2417846959426295558045696 1 (N 2417846955485645884096512 1 (N 2417846711657947308490752 1 (N 2417846711165366099247104 1 e e) e) (N 2417846957455970721071104 1 (N 2417846956470808302583808 1 e e) e)) (N 2417846963366945231994880 1 (N 2417846962381782813507584 0 (N 2417846960411457976532992 0 e e) e) (N 2417846964352107650482176 1 e e))))

private def nodes53 : Tab :=
  (N 2417847540971189628305408 1 (N 2417847289262191704801280 1 (N 2417847162668820929183744 2 (N 2417847090699187821477888 1 (N 2417847081586435450470400 1 e e) e) (N 2417847288769610495557632 1 (N 2417847162915111533805568 3 e e) e)) (N 2417847459888804149592064 1 (N 2417847343393348163469312 1 (N 2417847333788014583218176 1 e e) e) (N 2417847469740428334465024 1 e e))) (N 2417847595102346086973440 1 (N 2417847586235884320587776 5 (N 2417847585989593715965952 4 (N 2417847541956352046792704 1 e e) e) (N 2417847586974756134453248 5 (N 2417847586482174925209600 5 e e) e)) (N 2417847596087508505460736 5 (N 2417847595841217900838912 2 (N 2417847595594927296217088 1 e e) e) (N 2417847667071979194679296 1 e e))))

private def nodes54 : Tab :=
  (N 2417848172460299878662144 7 (N 2417848092363076818436096 1 (N 2417848045374347893800960 2 (N 2417847920997592559779840 1 (N 2417847919273558327427072 1 e e) e) (N 2417848090392751981461504 1 (N 2417848047344672730775552 3 e e) e)) (N 2417848171721428064796672 8 (N 2417848171475137460174848 6 (N 2417848101475829189443584 1 e e) e) (N 2417848171967718669418496 7 e e))) (N 2417848300038833072766976 0 (N 2417848173445462297149440 8 (N 2417848173199171692527616 1 (N 2417848172706590483283968 1 e e) e) (N 2417848297575927026548736 0 (N 2417848173691752901771264 13 e e) e)) (N 2417849054180664424792064 1 (N 2417848805427153756749824 0 (N 2417848801979085292044288 0 e e) e) (N 2417849058121314098741248 1 e e))))

private def nodes55 : Tab :=
  (N 2417849308845149603758080 0 (N 2417849184468394269736960 3 (N 2417849180281453991165952 2 (N 2417849112252470557409280 1 (N 2417849103139718186401792 1 e e) e) (N 2417849184222103665115136 2 (N 2417849180527744595787776 3 e e) e)) (N 2417849307367405976027136 1 (N 2417849306874824766783488 1 (N 2417849306382243557539840 1 e e) e) (N 2417849308352568394514432 1 e e))) (N 2417849351400647645200384 1 (N 2417849310815474440732672 1 (N 2417849310322893231489024 1 (N 2417849309830312022245376 0 e e) e) (N 2417849346923436296896512 1 e e)) (N 2417849401054592755564544 1 (N 2417849391941840384557056 1 (N 2417849364946630899400704 1 e e) e) (N 2417849473024225863270400 2 e e))))

private def nodes56 : Tab :=
  (N 2417849612714979148955648 0 (N 2417849599617596638887936 1 (N 2417849558583822690287616 0 (N 2417849491293711070396416 1 (N 2417849477501437211574272 1 e e) e) (N 2417849599125015429644288 1 (N 2417849563509634782724096 0 e e) e)) (N 2417849604094807987191808 4 (N 2417849603848517382569984 4 (N 2417849603602226777948160 3 e e) e) (N 2417849608528038870384640 1 e e))) (N 2417849770244209083678720 1 (N 2417849617640791241392128 4 (N 2417849617394500636770304 2 (N 2417849617148210032148480 1 e e) e) (N 2417849653748753097555968 1 (N 2417849644143419517304832 1 e e) e)) (N 2417849852311756980879360 1 (N 2417849851326594562392064 1 (N 2417849780095833268551680 1 e e) e) (N 2417849855803805910695936 1 e e))))

private def nodes57 : Tab :=
  (N 2417849978658837151875072 1 (N 2417849905457751021060096 1 (N 2417849896591289254674432 5 (N 2417849896344998650052608 4 (N 2417849870334951583383552 1 e e) e) (N 2417849897330161068539904 5 (N 2417849896837579859296256 5 e e) e)) (N 2417849906442913439547392 5 (N 2417849906196622834925568 2 (N 2417849905950332230303744 1 e e) e) (N 2417849977427384128765952 1 e e))) (N 2417850362177289013166080 1 (N 2417850355729752827887616 2 (N 2417850231352997493866496 1 (N 2417850229628963261513728 1 e e) e) (N 2417850360206964176191488 1 (N 2417850357700077664862208 3 e e) e)) (N 2417850402718481752522752 1 (N 2417850400748156915548160 1 (N 2417850375723272267366400 1 e e) e) (N 2417850411831234123530240 1 e e))))

private def nodes58 : Tab :=
  (N 2417850506578350112243712 1 (N 2417850483800867231236096 8 (N 2417850482815704812748800 7 (N 2417850482323123603505152 7 (N 2417850482076832998883328 8 e e) e) (N 2417850483554576626614272 1 (N 2417850483061995417370624 1 e e) e)) (N 2417850502070352438362112 3 (N 2417850486307753742565376 2 (N 2417850484047157835857920 13 e e) e) (N 2417850502101138763939840 4 e e))) (N 2417850607931331960635392 0 (N 2417850556232295222607872 1 (N 2417850547119542851600384 1 (N 2417850520124333366444032 1 e e) e) (N 2417850574286276150689792 0 (N 2417850567390139221278720 0 e e) e)) (N 2417850612654833913561088 6 (N 2417850612408543308939264 4 (N 2417850610394238006853632 0 e e) e) (N 2417850614871449355157504 1 e e))))

private def nodes59 : Tab :=
  (N 2417850738509332875313152 2 (N 2417850628448218934935552 12 (N 2417850628171142004736000 6 (N 2417850625954526563139584 0 (N 2417850621521295679946752 0 e e) e) (N 2417850628417432609357824 9 (N 2417850628201928330313728 8 e e) e)) (N 2417850713761525157330944 0 (N 2417850646471413537439744 1 (N 2417850632679139678617600 1 e e) e) (N 2417850718687337249767424 0 e e))) (N 2417850754795299105931264 4 (N 2417850754302717896687616 4 (N 2417850754271931571109888 3 (N 2417850739001914084556800 2 e e) e) (N 2417850754764512780353536 3 e e)) (N 2417850759272510454235136 4 (N 2417850759026219849613312 4 (N 2417850758779929244991488 3 e e) e) (N 2417850763705741337427968 1 e e))))

private def nodes60 : Tab :=
  (N 2417851006504297029435392 4 (N 2417850925421911550722048 1 (N 2417850772818493708435456 4 (N 2417850772572203103813632 2 (N 2417850772325912499191808 1 e e) e) (N 2417850808926455564599296 1 (N 2417850799321121984348160 1 e e) e)) (N 2417850991696074426548224 2 (N 2417850990710912008060928 2 (N 2417850935273535735595008 1 e e) e) (N 2417851006473510703857664 3 e e))) (N 2417851051522701117095936 4 (N 2417851010981508377739264 1 (N 2417851007489459447922688 4 (N 2417851007458673122344960 3 e e) e) (N 2417851025512654050426880 1 (N 2417851011966670796226560 1 e e) e)) (N 2417851052507863535583232 5 (N 2417851052015282326339584 5 (N 2417851051768991721717760 5 e e) e) (N 2417851060635453488103424 1 e e))))

private def nodes61 : Tab :=
  (N 2417851115782558690836480 0 (N 2417851079674596834672640 1 (N 2417851063896604976087040 2 (N 2417851061620615906590720 5 (N 2417851061374325301968896 2 e e) e) (N 2417851079659203671883776 3 (N 2417851071793297486774272 1 e e) e)) (N 2417851097713184599965696 1 (N 2417851084167201345765376 1 (N 2417851079689989997461504 5 e e) e) (N 2417851112334490226130944 0 e e))) (N 2417851125924453945442304 1 (N 2417851120259770039140352 1 (N 2417851118043154597543936 2 (N 2417851116811701574434816 3 e e) e) (N 2417851124708394085122048 5 (N 2417851124693000922333184 4 e e) e)) (N 2417851132605086595809280 5 (N 2417851132574300270231552 4 (N 2417851130357684828635136 0 e e) e) (N 2417851133805753293340672 4 e e))))

private def nodes62 : Tab :=
  (N 2417851198140377657769984 3 (N 2417851189997394542460928 4 (N 2417851151875127384211456 0 (N 2417851144978990454800384 0 (N 2417851133836539618918400 5 e e) e) (N 2417851187983089240375296 0 (N 2417851185520183194157056 0 e e) e)) (N 2417851196893531471872000 1 (N 2417851192460300588679168 1 (N 2417851190243685147082752 6 e e) e) (N 2417851197894087053148160 2 e e))) (N 2417851206006283842879488 9 (N 2417851205759993238257664 6 (N 2417851203543377796661248 0 (N 2417851199110146913468416 0 e e) e) (N 2417851205790779563835392 10 (N 2417851205775386401046528 2 e e) e)) (N 2417851210267990912139264 1 (N 2417851206037070168457216 15 (N 2417851206021677005668352 3 e e) e) (N 2417851224060264770961408 1 e e))))

private def nodes63 : Tab :=
  (N 2417851332384150339452928 5 (N 2417851331860782804631552 3 (N 2417851316590765318078464 2 (N 2417851316098184108834816 2 (N 2417851296276188483289088 0 e e) e) (N 2417851324487457828765696 1 (N 2417851323994876619522048 1 e e) e)) (N 2417851332353364013875200 3 (N 2417851331891569130209280 5 (N 2417851331876175967420416 1 e e) e) (N 2417851332368757176664064 1 e e))) (N 2417851345481532849520640 0 (N 2417851336861361687756800 4 (N 2417851336615071083134976 4 (N 2417851336368780478513152 3 e e) e) (N 2417851341294592570949632 1 e e)) (N 2417851350407344941957120 4 (N 2417851350161054337335296 2 (N 2417851349914763732713472 1 e e) e) (N 2417851352691030592847872 2 e e))))

private def nodes64 : Tab :=
  (N 2417851376909973217869824 6 (N 2417851369013280707182592 4 (N 2417851368469022451433472 1 (N 2417851368453629288644608 3 (N 2417851364536069358878720 1 e e) e) (N 2417851368484415614222336 6 (N 2417851368476719032827904 1 e e) e)) (N 2417851372961626962526208 6 (N 2417851372953930381131776 5 (N 2417851370737314939535360 2 e e) e) (N 2417851376894580055080960 5 e e))) (N 2417851386507610216726528 6 (N 2417851384775879402979328 5 (N 2417851382559263961382912 1 (N 2417851378618614287433728 1 e e) e) (N 2417851386499913635332096 5 (N 2417851384806665728557056 6 e e) e)) (N 2417851401128915842891776 0 (N 2417851386530699960909824 6 (N 2417851386515306798120960 6 e e) e) (N 2417851404576984307597312 0 e e))))

private def nodes65 : Tab :=
  (N 2417851422600178910101504 4 (N 2417851413502819701882880 6 (N 2417851409554473446539264 1 (N 2417851409054195655901184 1 (N 2417851406837580214304768 2 e e) e) (N 2417851413495123120488448 1 (N 2417851413487426539094016 4 e e) e)) (N 2417851421368725886992384 4 (N 2417851419152110445395968 0 (N 2417851414718879562203136 1 e e) e) (N 2417851421399512212570112 5 e e))) (N 2417851474314608810917888 0 (N 2417851422630965235679232 5 (N 2417851422615572072890368 6 (N 2417851422607875491495936 1 e e) e) (N 2417851440669553000972288 0 (N 2417851433773416071561216 0 e e) e)) (N 2417851479038110763843584 6 (N 2417851478791820159221760 4 (N 2417851476777514857136128 0 e e) e) (N 2417851481254726205440000 1 e e))))

private def nodes66 : Tab :=
  (N 2417851494800709459640320 9 (N 2417851492337803413422080 0 (N 2417851487904572530229248 0 (N 2417851486934803274530816 3 (N 2417851486688512669908992 2 e e) e) (N 2417851490883149529874432 3 (N 2417851490636858925252608 2 e e) e)) (N 2417851494577508599201792 2 (N 2417851494569812017807360 2 (N 2417851494554418855018496 6 e e) e) (N 2417851494585205180596224 12 e e))) (N 2417851497088243401228288 10 (N 2417851494831495785218048 18 (N 2417851494823799203823616 3 (N 2417851494816102622429184 3 e e) e) (N 2417851497084395110531072 8 (N 2417851495114070273556480 6 e e) e)) (N 2417851502995369621454848 7 (N 2417851499062416528900096 8 (N 2417851499054719947505664 7 e e) e) (N 2417851503010762784243712 8 e e))))

private def nodes67 : Tab :=
  (N 2417851512873931841208320 1 (N 2417851512846993806327808 13 (N 2417851508933282167259136 1 (N 2417851508906344132378624 1 (N 2417851504984935911915520 1 e e) e) (N 2417851510907455294930944 10 (N 2417851510876668969353216 8 e e) e)) (N 2417851512862386969116672 14 (N 2417851512854690387722240 14 (N 2417851512850842097025024 16 e e) e) (N 2417851512866235259813888 1 e e))) (N 2417851517351143189512192 5 (N 2417851513410493515563008 4 (N 2417851512881628422602752 22 (N 2417851512877780131905536 16 e e) e) (N 2417851515384666643234816 1 (N 2417851515134527747915776 2 e e) e)) (N 2417851521291792863461376 5 (N 2417851517358839770906624 7 (N 2417851517354991480209408 1 e e) e) (N 2417851521307186026250240 6 e e))))

private def nodes68 : Tab :=
  (N 2417851550003339999576064 3 (N 2417851530904823025106944 7 (N 2417851529203878536937472 6 (N 2417851529173092211359744 5 (N 2417851526956476769763328 1 e e) e) (N 2417851530900974734409728 1 (N 2417851530897126443712512 5 e e) e)) (N 2417851545526128651272192 0 (N 2417851530927912769290240 6 (N 2417851530912519606501376 6 e e) e) (N 2417851548974197115977728 0 e e))) (N 2417851557892335928868864 1 (N 2417851553951686254919680 1 (N 2417851553451408464281600 1 (N 2417851551234793022685184 2 e e) e) (N 2417851557884639347474432 4 (N 2417851555925859382591488 1 e e) e)) (N 2417851559116092370583552 1 (N 2417851557900032510263296 7 (N 2417851557896184219566080 1 e e) e) (N 2417851563549323253776384 0 e e))))

private def nodes69 : Tab :=
  (N 2417851571253326351695872 7 (N 2417851567312676677746688 6 (N 2417851567008936590573568 1 (N 2417851566997391718481920 4 (N 2417851565796725020950528 5 e e) e) (N 2417851567028178044059648 5 (N 2417851567012784881270784 7 e e) e)) (N 2417851569284925660069888 2 (N 2417851569283001514721280 8 (N 2417851568299763241582592 2 e e) e) (N 2417851569286849805418496 12 e e))) (N 2417851577181618170757120 1 (N 2417851575209369188433920 8 (N 2417851575193976025645056 7 (N 2417851571261022933090304 8 e e) e) (N 2417851577164300862619648 1 (N 2417851576196455752269824 1 e e) e)) (N 2417851578170628879941632 1 (N 2417851578166780589244416 1 (N 2417851577183542316105728 2 e e) e) (N 2417851580137105426219008 1 e e))))

private def nodes70 : Tab :=
  (N 2417851585047524355866624 3 (N 2417851583106061699121152 10 (N 2417851581131888571449344 1 (N 2417851581122267844706304 0 (N 2417851581104950536568832 1 e e) e) (N 2417851583092592681680896 0 (N 2417851583075275373543424 8 e e) e)) (N 2417851584093148262957056 5 (N 2417851584077755100168192 1 (N 2417851584062361937379328 3 e e) e) (N 2417851585045600210518016 13 e e))) (N 2417851585066765809352704 1 (N 2417851585060993373306880 14 (N 2417851585053296791912448 14 (N 2417851585049448501215232 19 e e) e) (N 2417851585064841664004096 2 (N 2417851585062917518655488 1 e e) e)) (N 2417851585076386536095744 16 (N 2417851585072538245398528 1 (N 2417851585070614100049920 1 e e) e) (N 2417851585078310681444352 5 e e))))

private def nodes71 : Tab :=
  (N 2417851595214433500004352 1 (N 2417851589553597884399616 1 (N 2417851587583273047425024 1 (N 2417851587333134152105984 2 (N 2417851585609099919753216 4 e e) e) (N 2417851589549749593702400 5 (N 2417851588570359611260928 1 e e) e)) (N 2417851593490399267651584 5 (N 2417851589557446175096832 8 (N 2417851589555522029748224 1 e e) e) (N 2417851593505792430440448 6 e e))) (N 2417851603101505283948544 1 (N 2417851601402484941127680 6 (N 2417851601371698615549952 5 (N 2417851599155083173953536 1 e e) e) (N 2417851603095732847902720 5 e e)) (N 2417851603126519173480448 6 (N 2417851603111126010691584 6 (N 2417851603103429429297152 8 e e) e) (N 2417851603411979879841792 6 e e))))

private def nodes72 : Tab :=
  (N 2417851612789302236282880 1 (N 2417851607352629553790976 7 (N 2417851605384228862164992 2 (N 2417851605382304716816384 8 (N 2417851604892609725595648 2 e e) e) (N 2417851605386153007513600 14 (N 2417851605385190934839296 2 e e) e)) (N 2417851611308672390529024 8 (N 2417851611293279227740160 7 (N 2417851607360326135185408 8 e e) e) (N 2417851612295758954364928 1 e e))) (N 2417851616244105209708544 1 (N 2417851613281883445526528 1 (N 2417851613280921372852224 1 (N 2417851613263604064714752 1 e e) e) (N 2417851614269932082036736 1 (N 2417851613282845518200832 3 e e) e)) (N 2417851617221571046801408 0 (N 2417851617204253738663936 1 (N 2417851616737648491626496 1 e e) e) (N 2417851617230229700870144 1 e e))))

private def nodes73 : Tab :=
  (N 2417851620185716956332032 0 (N 2417851619191895883776000 0 (N 2417851618707973328601088 1 (N 2417851617724735055462400 1 (N 2417851617722810910113792 1 e e) e) (N 2417851619174578575638528 8 (N 2417851618711821619298304 1 e e) e)) (N 2417851620161665139474432 3 (N 2417851619205364901216256 10 (N 2417851619200554537844736 0 e e) e) (N 2417851620177058302263296 1 e e))) (N 2417851621144903412613120 13 (N 2417851620670601584181248 1 (N 2417851620655208421392384 3 (N 2417851620192451465052160 5 e e) e) (N 2417851620685994746970112 6 (N 2417851620678298165575680 1 e e) e)) (N 2417851621148751703310336 22 (N 2417851621147789630636032 3 (N 2417851621146827557961728 3 e e) e) (N 2417851621152599994007552 14 e e))))

private def nodes74 : Tab :=
  (N 2417851621177613883539456 5 (N 2417851621170879374819328 1 (N 2417851621164144866099200 3 (N 2417851621163182793424896 1 (N 2417851621162220720750592 1 e e) e) (N 2417851621169917302145024 1 (N 2417851621166069011447808 1 e e) e)) (N 2417851621174727665516544 1 (N 2417851621172803520167936 1 (N 2417851621171841447493632 2 e e) e) (N 2417851621175689738190848 16 e e))) (N 2417851621707441049174016 23 (N 2417851621214859839930368 19 (N 2417851621179538028888064 33 (N 2417851621178575956213760 6 e e) e) (N 2417851621461631480889344 31 (N 2417851621461150444552192 25 e e) e)) (N 2417851622201946403766272 25 (N 2417851622200022258417664 22 (N 2417851621708403121848320 27 e e) e) (N 2417851622446312863039488 2 e e))))

private def nodes75 : Tab :=
  (N 2417851623435323572224000 41 (N 2417851623431956317863936 43 (N 2417851623185184676904960 23 (N 2417851622942261326643200 2 (N 2417851622938894072283136 2 e e) e) (N 2417851623431475281526784 35 (N 2417851623189032967602176 27 e e) e)) (N 2417851623433880463212544 2 (N 2417851623433399426875392 37 (N 2417851623432437354201088 37 e e) e) (N 2417851623434842535886848 2 e e))) (N 2417851625155509513879552 22 (N 2417851623682576249520128 1 (N 2417851623677765886148608 1 (N 2417851623435804608561152 55 e e) e) (N 2417851624669662813356032 1 (N 2417851624662928304635904 1 e e) e)) (N 2417851625402281154838528 36 (N 2417851625401800118501376 29 (N 2417851625163206095273984 25 e e) e) (N 2417851625409496699895808 33 e e))))

private def nodes76 : Tab :=
  (N 2417851628110996769341440 1 (N 2417851625654825231843328 1 (N 2417851625650014868471808 30 (N 2417851625649052795797504 34 (N 2417851625648090723123200 29 e e) e) (N 2417851625652901086494720 1 (N 2417851625651939013820416 30 e e) e)) (N 2417851626140671932366848 1 (N 2417851625656749377191936 41 (N 2417851625655787304517632 33 e e) e) (N 2417851626150292659109888 1 e e))) (N 2417851629357842955239424 35 (N 2417851629111552350617600 27 (N 2417851629096159187828736 23 (N 2417851628124465786781696 1 e e) e) (N 2417851629342930828787712 37 (N 2417851629342449792450560 30 e e) e)) (N 2417851629589702469746688 33 (N 2417851629588740397072384 28 (N 2417851629358323991576576 43 e e) e) (N 2417851629604133559861248 33 e e))))

private def nodes77 : Tab :=
  (N 2417851630345410555412480 1 (N 2417851630094790623756288 1 (N 2417851630085169897013248 30 (N 2417851630083245751664640 33 (N 2417851630081321606316032 29 e e) e) (N 2417851630090942333059072 1 (N 2417851630089018187710464 30 e e) e)) (N 2417851630239685640454144 19 (N 2417851630098638914453504 41 (N 2417851630096714769104896 34 e e) e) (N 2417851630327612210937856 1 e e))) (N 2417851630838953837330432 1 (N 2417851630732266849697792 23 (N 2417851630486457281413120 31 (N 2417851630485976245075968 25 e e) e) (N 2417851630820193420181504 1 (N 2417851630733228922372096 27 e e) e)) (N 2417851631224848058941440 22 (N 2417851631085725478289408 2 (N 2417851631066484024803328 2 e e) e) (N 2417851631226772204290048 25 e e))))

private def nodes78 : Tab :=
  (N 2417851631967087127166976 2 (N 2417851631332016082911232 3 (N 2417851631314698774773760 6 (N 2417851631313736702099456 6 (N 2417851631313255665762304 6 e e) e) (N 2417851631331535046574080 1 (N 2417851631330572973899776 1 e e) e)) (N 2417851631473543845249024 2 (N 2417851631471138663563264 2 (N 2417851631332497119248384 6 e e) e) (N 2417851631963719872806912 2 e e))) (N 2417851632456301082050560 35 (N 2417851632297937047912448 1 (N 2417851632213858768125952 27 (N 2417851632210010477428736 23 e e) e) (N 2417851632319583683084288 1 (N 2417851632301785338609664 1 e e) e)) (N 2417851632458225227399168 37 (N 2417851632457263154724864 37 (N 2417851632456782118387712 43 e e) e) (N 2417851632458706263736320 2 e e))))

private def nodes79 : Tab :=
  (N 2417851634293756810756096 1 (N 2417851633694488613879808 1 (N 2417851632702591686672384 1 (N 2417851632460630409084928 55 (N 2417851632460149372747776 41 e e) e) (N 2417851633687754105159680 1 (N 2417851632707402050043904 1 e e) e)) (N 2417851634268261884887040 1 (N 2417851634188031895797760 25 (N 2417851634180335314403328 22 e e) e) (N 2417851634275958466281472 1 e e))) (N 2417851634672916523646976 29 (N 2417851634434322500419584 33 (N 2417851634427106955362304 36 (N 2417851634426625919025152 29 e e) e) (N 2417851634434803536756736 41 e e)) (N 2417851634676764814344192 30 (N 2417851634674840668995584 30 (N 2417851634673878596321280 34 e e) e) (N 2417851634677726887018496 1 e e))))

private def nodes80 : Tab :=
  (N 2417851635034071733633024 2 (N 2417851634840025111199744 1 (N 2417851634752098540716032 19 (N 2417851634681575177715712 41 (N 2417851634680613105041408 33 e e) e) (N 2417851634787300092674048 1 (N 2417851634760843094130688 1 e e) e)) (N 2417851634998870181675008 31 (N 2417851634998389145337856 25 (N 2417851634857823455674368 1 e e) e) (N 2417851635007133698752512 2 e e))) (N 2417851635253905339711488 5 (N 2417851635244679749959680 23 (N 2417851635175118459633664 1 (N 2417851635165497732890624 1 e e) e) (N 2417851635253424303374336 4 (N 2417851635245641822633984 27 e e) e)) (N 2417851635279881301917696 1 (N 2417851635271222647848960 0 (N 2417851635254386376048640 5 e e) e) (N 2417851635280362338254848 3 e e))))

private def nodes81 : Tab :=
  (N 2417851635825668566024192 6 (N 2417851635739185104551936 25 (N 2417851635578896925065216 2 (N 2417851635351366737592320 1 (N 2417851635332606320443392 1 e e) e) (N 2417851635737260959203328 22 (N 2417851635598138378551296 2 e e) e)) (N 2417851635774386656509952 1 (N 2417851635747929657966592 1 (N 2417851635746005512617984 1 e e) e) (N 2417851635825187529687040 5 e e))) (N 2417851635844910019510272 6 (N 2417851635842985874161664 1 (N 2417851635827111675035648 6 (N 2417851635826149602361344 6 e e) e) (N 2417851635844428983173120 3 (N 2417851635843947946835968 1 e e) e)) (N 2417851636476132773068800 2 (N 2417851635985956745510912 2 (N 2417851635983551563825152 2 e e) e) (N 2417851636479500027428864 2 e e))))

private def nodes82 : Tab :=
  (N 2417851636971119163998208 2 (N 2417851636831996583346176 1 (N 2417851636735016221802496 1 (N 2417851636731167931105280 1 (N 2417851636726271668387840 27 e e) e) (N 2417851636814198238871552 1 (N 2417851636761473220345856 1 e e) e)) (N 2417851636969676054986752 37 (N 2417851636969195018649600 43 (N 2417851636968713982312448 35 e e) e) (N 2417851636970638127661056 37 e e))) (N 2417851637008304990846976 50 (N 2417851636973043309346816 55 (N 2417851636972562273009664 41 (N 2417851636972081236672512 2 e e) e) (N 2417851637008244861304832 31 (N 2417851636977458535727104 25 e e) e)) (N 2417851637096231561330688 1 (N 2417851637043506542804992 1 (N 2417851637017049544261632 1 e e) e) (N 2417851637114029905805312 1 e e))))

private def nodes83 : Tab :=
  (N 2417851637255076631805952 82 (N 2417851637241547484823552 0 (N 2417851637219814950305792 1 (N 2417851637215004586934272 1 (N 2417851637149291587305472 1 e e) e) (N 2417851637224230176686080 41 (N 2417851637223749140348928 33 e e) e)) (N 2417851637254595595468800 66 (N 2417851637254535465926656 41 (N 2417851637250206138892288 0 e e) e) (N 2417851637255016502263808 51 e e))) (N 2417851637471001817645056 35 (N 2417851637421704183021568 1 (N 2417851637290278183763968 2 (N 2417851637263340148883456 2 e e) e) (N 2417851637470039744970752 30 (N 2417851637431324909764608 1 e e) e)) (N 2417851637501788143222784 43 (N 2417851637500886200090624 60 (N 2417851637500826070548480 37 e e) e) (N 2417851637501848272764928 70 e e))))

private def nodes84 : Tab :=
  (N 2417851637962620954214400 29 (N 2417851637537049824722944 5 (N 2417851637527429097979904 0 (N 2417851637510592826179584 5 (N 2417851637510111789842432 5 e e) e) (N 2417851637536568788385792 3 (N 2417851637536087752048640 1 e e) e)) (N 2417851637835103375196160 2 (N 2417851637607573187723264 1 (N 2417851637588812770574336 1 e e) e) (N 2417851637854344828682240 2 e e))) (N 2417851638004136108097536 1 (N 2417851637993467409334272 58 (N 2417851637993407279792128 36 (N 2417851637964545099563008 33 e e) e) (N 2417851637995391554682880 66 (N 2417851637995331425140736 41 e e) e)) (N 2417851638081875016155136 6 (N 2417851638081393979817984 5 (N 2417851638030593106640896 1 e e) e) (N 2417851638082356052492288 6 e e))))

private def nodes85 : Tab :=
  (N 2417851638171609767870464 1 (N 2417851638120984988352512 23 (N 2417851638100635433304064 3 (N 2417851638100154396966912 1 (N 2417851638099192324292608 1 e e) e) (N 2417851638105561760792576 25 (N 2417851638101116469641216 6 e e) e)) (N 2417851638136408215912448 77 (N 2417851638136378151141376 27 (N 2417851638136348086370304 31 e e) e) (N 2417851638145152769327104 1 e e))) (N 2417851638224334786396160 6 (N 2417851638208911558836224 4 (N 2417851638206901514141696 1 (N 2417851638200167005421568 1 e e) e) (N 2417851638224304721625088 5 (N 2417851638211316740521984 3 e e) e)) (N 2417851638239697884413952 5 (N 2417851638235368557379584 0 (N 2417851638226709903310848 1 e e) e) (N 2417851638239758013956096 7 e e))))

private def nodes86 : Tab :=
  (N 2417851638369650709889024 0 (N 2417851638347918175371264 1 (N 2417851638263925794930688 1 (N 2417851638242163195641856 7 (N 2417851638242133130870784 6 e e) e) (N 2417851638343107811999744 1 (N 2417851638277394812370944 1 e e) e)) (N 2417851638367275592974336 30 (N 2417851638352333401751552 41 (N 2417851638351852365414400 33 e e) e) (N 2417851638367756629311488 37 e e))) (N 2417851638383149792100352 43 (N 2417851638382668755763200 35 (N 2417851638382638690992128 41 (N 2417851638378309363957760 0 e e) e) (N 2417851638383119727329280 51 (N 2417851638382698820534272 101 e e) e)) (N 2417851638418381408829440 2 (N 2417851638391443373948928 2 (N 2417851638383179856871424 125 e e) e) (N 2417851638549807408087040 1 e e))))

private def nodes87 : Tab :=
  (N 2417851638637733978570752 4 (N 2417851638628959360385024 33 (N 2417851638613566197596160 28 (N 2417851638599105042710528 35 (N 2417851638598142970036224 30 e e) e) (N 2417851638628929295613952 37 (N 2417851638614528270270464 33 e e) e)) (N 2417851638629921433059328 39 (N 2417851638629891368288256 43 (N 2417851638628989425156096 93 e e) e) (N 2417851638629951497830400 109 e e))) (N 2417851638664672013451264 3 (N 2417851638655532323045376 0 (N 2417851638638696051245056 5 (N 2417851638638215014907904 5 e e) e) (N 2417851638664190977114112 1 e e)) (N 2417851638685036600885248 23 (N 2417851638669613373325312 25 (N 2417851638665153049788416 5 e e) e) (N 2417851638692748214665216 22 e e))))

private def nodes88 : Tab :=
  (N 2417851638727949766623232 1 (N 2417851638709189349474304 6 (N 2417851638700459828445184 102 (N 2417851638700444796059648 25 (N 2417851638700429763674112 27 e e) e) (N 2417851638704860022439936 3 (N 2417851638701492768079872 5 e e) e)) (N 2417851638716915995639808 7 (N 2417851638716885930868736 6 (N 2417851638709204381859840 7 e e) e) (N 2417851638720253185228800 1 e e))) (N 2417851638735706477559808 8 (N 2417851638735646348017664 6 (N 2417851638732339223199744 8 (N 2417851638732279093657600 6 e e) e) (N 2417851638735676412788736 7 (N 2417851638735661380403200 7 e e) e)) (N 2417851638772963171368960 4 (N 2417851638770953126674432 1 (N 2417851638764218617954304 1 e e) e) (N 2417851638775368353054720 3 e e))))

private def nodes89 : Tab :=
  (N 2417851638841446424903680 1 (N 2417851638806154678632448 5 (N 2417851638799420169912320 0 (N 2417851638790761515843584 1 (N 2417851638788386398928896 7 e e) e) (N 2417851638803809626488832 7 (N 2417851638803749496946688 5 e e) e)) (N 2417851638806214808174592 7 (N 2417851638806184743403520 7 (N 2417851638806169711017984 1 e e) e) (N 2417851638827977407463424 1 e e))) (N 2417851638931808241844224 37 (N 2417851638915903977947136 33 (N 2417851638911969787904000 1 (N 2417851638907159424532480 1 e e) e) (N 2417851638931327205507072 30 (N 2417851638916385014284288 41 e e) e)) (N 2417851638939519855624192 36 (N 2417851638939038819287040 29 (N 2417851638933702322421760 0 e e) e) (N 2417851638942360976490496 0 e e))))

private def nodes90 : Tab :=
  (N 2417851638955479954096128 37 (N 2417851638947216437018624 41 (N 2417851638946750433067008 134 (N 2417851638946735400681472 33 (N 2417851638946720368295936 35 e e) e) (N 2417851638947201404633088 43 (N 2417851638947171339862016 51 e e) e)) (N 2417851638951631663398912 41 (N 2417851638947783372701696 35 (N 2417851638947231469404160 166 e e) e) (N 2417851638951639179591680 66 e e))) (N 2417851638974721407582208 2 (N 2417851638963206600261632 39 (N 2417851638963176535490560 37 (N 2417851638955494986481664 39 e e) e) (N 2417851638967062407151616 23 (N 2417851638967024826187776 2 e e) e)) (N 2417851638978629827821568 66 (N 2417851638978569698279424 43 (N 2417851638974774020931584 22 e e) e) (N 2417851638982417988976640 55 e e))))

private def nodes91 : Tab :=
  (N 2417851638998941801906176 7 (N 2417851638982485634711552 184 (N 2417851638982455569940480 27 (N 2417851638982448053747712 57 (N 2417851638982433021362176 57 e e) e) (N 2417851638982478118518784 82 (N 2417851638982470602326016 25 e e) e)) (N 2417851638991222671933440 1 (N 2417851638986885828706304 3 (N 2417851638983518574346240 5 e e) e) (N 2417851638991230188126208 8 e e))) (N 2417851639017672154284032 6 (N 2417851639014304899923968 6 (N 2417851639009975572889600 1 (N 2417851639002278991495168 1 e e) e) (N 2417851639014365029466112 8 e e)) (N 2417851639017702219055104 7 (N 2417851639017687186669568 8 (N 2417851639017679670476800 1 e e) e) (N 2417851639017732283826176 8 e e))))

private def nodes92 : Tab :=
  (N 2417851639088203033477120 1 (N 2417851639072787322109952 1 (N 2417851639057394159321088 3 (N 2417851639054988977635328 4 (N 2417851639052978932940800 1 e e) e) (N 2417851639070412205195264 8 (N 2417851639070404689002496 1 e e) e)) (N 2417851639085835432755200 7 (N 2417851639085775303213056 5 (N 2417851639081445976178688 0 e e) e) (N 2417851639088180484898816 5 e e))) (N 2417851639092648324628480 33 (N 2417851639088796275834880 35 (N 2417851639088240614440960 7 (N 2417851639088210549669888 8 e e) e) (N 2417851639092644566532096 41 (N 2417851639090724179279872 29 e e) e)) (N 2417851639104219503394816 39 (N 2417851639096507889614848 39 (N 2417851639092652082724864 99 e e) e) (N 2417851639106147406839808 29 e e))))

private def nodes93 : Tab :=
  (N 2417851639119616424280064 1 (N 2417851639113859020619776 31 (N 2417851639109995697537024 30 (N 2417851639108075310284800 56 (N 2417851639108071552188416 33 e e) e) (N 2417851639113843988234240 30 (N 2417851639110003213729792 31 e e) e)) (N 2417851639115786924064768 22 (N 2417851639115768133582848 1 (N 2417851639115734310715392 2 e e) e) (N 2417851639119582601412608 43 e e))) (N 2417851639123434650206208 41 (N 2417851639121540569628672 34 (N 2417851639121510504857600 36 (N 2417851639119642730954752 66 e e) e) (N 2417851639123430892109824 55 (N 2417851639121570634399744 92 e e) e)) (N 2417851639123460956880896 57 (N 2417851639123445924495360 57 (N 2417851639123438408302592 127 e e) e) (N 2417851639123464714977280 41 e e))))

private def nodes94 : Tab :=
  (N 2417851639139954705039360 7 (N 2417851639123498537844736 291 (N 2417851639123483505459200 25 (N 2417851639123479747362816 42 (N 2417851639123472231170048 42 e e) e) (N 2417851639123494779748352 107 (N 2417851639123491021651968 82 e e) e)) (N 2417851639132239333163008 1 (N 2417851639127898731839488 3 (N 2417851639124531477479424 5 e e) e) (N 2417851639132243091259392 9 e e))) (N 2417851639158696331706368 1 (N 2417851639155317803057152 6 (N 2417851639150988476022784 1 (N 2417851639143291894628352 1 e e) e) (N 2417851639158685057417216 6 (N 2417851639155377932599296 8 e e) e)) (N 2417851639158745186959360 8 (N 2417851639158715122188288 7 (N 2417851639158700089802752 9 e e) e) (N 2417851639159302727401472 35 e e))))

private def nodes95 : Tab :=
  (N 2417851639178578003755008 33 (N 2417851639167014341181440 39 (N 2417851639163154776195072 33 (N 2417851639163151018098688 41 (N 2417851639162194582568960 30 e e) e) (N 2417851639163158534291456 134 (N 2417851639163156655243264 35 e e) e)) (N 2417851639177617810128896 28 (N 2417851639176653858406400 29 (N 2417851639174725954961408 39 e e) e) (N 2417851639178544180887552 2 e e))) (N 2417851639185329423908864 29 (N 2417851639180509665296384 31 (N 2417851639178581761851392 89 (N 2417851639178579882803200 33 e e) e) (N 2417851639184365472186368 31 e e)) (N 2417851639186291496583168 34 (N 2417851639186274585149440 1 (N 2417851639186240762281984 2 e e) e) (N 2417851639186293375631360 56 e e))))

private def nodes96 : Tab :=
  (N 2417851639192077085966336 92 (N 2417851639190139787280384 1 (N 2417851639189185230798848 31 (N 2417851639189177714606080 30 (N 2417851639187257327353856 31 e e) e) (N 2417851639190122875846656 1 (N 2417851639190089052979200 43 e e) e)) (N 2417851639192047021195264 34 (N 2417851639192016956424192 36 (N 2417851639190149182521344 66 e e) e) (N 2417851639192063932628992 1 e e))) (N 2417851639193941101772800 41 (N 2417851639193026005303296 33 (N 2417851639193010972917760 33 (N 2417851639192980908146688 37 e e) e) (N 2417851639193937343676416 55 (N 2417851639193041037688832 126 e e) e)) (N 2417851639193952376061952 57 (N 2417851639193944859869184 170 (N 2417851639193942980820992 43 e e) e) (N 2417851639193967408447488 57 e e))))

private def nodes97 : Tab :=
  (N 2417851639194003110363136 150 (N 2417851639193989957025792 66 (N 2417851639193978682736640 42 (N 2417851639193974924640256 107 (N 2417851639193973045592064 39 e e) e) (N 2417851639193988077977600 41 (N 2417851639193986198929408 42 e e) e)) (N 2417851639193997473218560 82 (N 2417851639193995594170368 42 (N 2417851639193991836073984 42 e e) e) (N 2417851639194001231314944 107 e e))) (N 2417851639195037929046016 67 (N 2417851639194555013660672 70 (N 2417851639194073977323520 57 (N 2417851639194004989411328 441 e e) e) (N 2417851639195036049997824 62 (N 2417851639194555953184768 105 e e) e)) (N 2417851639196479159009280 3 (N 2417851639196001880768512 65 (N 2417851639195998122672128 61 e e) e) (N 2417851639196483856629760 29 e e))))

private def nodes98 : Tab :=
  (N 2417851639198411760074752 263 (N 2417851639198405183406080 91 (N 2417851639197929784213504 99 (N 2417851639197922268020736 66 (N 2417851639197447808352256 30 e e) e) (N 2417851639198404243881984 129 (N 2417851639198403304357888 88 e e) e)) (N 2417851639198409881026560 35 (N 2417851639198408001978368 33 (N 2417851639198407062454272 91 e e) e) (N 2417851639198410820550656 129 e e))) (N 2417851639202732631392256 69 (N 2417851639202251595055104 75 (N 2417851639201785591103488 65 (N 2417851639201770558717952 61 e e) e) (N 2417851639202267566964736 119 (N 2417851639202266627440640 80 e e) e)) (N 2417851639209467140112384 62 (N 2417851639202749542825984 83 (N 2417851639202747663777792 74 e e) e) (N 2417851639209497204883456 67 e e))))

private def nodes99 : Tab :=
  (N 2417851639211907084189696 29 (N 2417851639211391285460992 69 (N 2417851639210429212786688 68 (N 2417851639209979180744704 121 (N 2417851639209978241220608 82 e e) e) (N 2417851639210461156605952 81 (N 2417851639210459277557760 74 e e) e)) (N 2417851639211700590215168 57 (N 2417851639211425108328448 83 (N 2417851639211421350232064 75 e e) e) (N 2417851639211872321798144 1 e e))) (N 2417851639213315430809600 3 (N 2417851639212664541937664 67 (N 2417851639212182566076416 105 (N 2417851639212181626552320 70 e e) e) (N 2417851639212871035912192 28 (N 2417851639212834394472448 1 e e) e)) (N 2417851639213796467146752 6 (N 2417851639213628493660160 65 (N 2417851639213353011773440 30 e e) e) (N 2417851639213797406670848 8 e e))))

private def nodes100 : Tab :=
  (N 2417851639215556397105152 99 (N 2417851639214105771900928 3 (N 2417851639213833108586496 33 (N 2417851639213831229538304 33 (N 2417851639213800225243136 7 e e) e) (N 2417851639213834987634688 126 (N 2417851639213834048110592 37 e e) e)) (N 2417851639215074421243904 30 (N 2417851639215067844575232 3 (N 2417851639214110469521408 29 e e) e) (N 2417851639215548880912384 66 e e))) (N 2417851639216031796297728 91 (N 2417851639215762891079680 31 (N 2417851639215728128688128 1 (N 2417851639215720612495360 1 e e) e) (N 2417851639216030856773632 129 (N 2417851639216029917249536 88 e e) e)) (N 2417851639216036493918208 35 (N 2417851639216034614870016 33 (N 2417851639216033675345920 91 e e) e) (N 2417851639216037433442304 129 e e))))

private def nodes101 : Tab :=
  (N 2417851639220685628243968 1 (N 2417851639219894179856384 119 (N 2417851639219583935578112 1 (N 2417851639219568903192576 1 (N 2417851639219412203995136 65 e e) e) (N 2417851639219893240332288 80 (N 2417851639219618697969664 31 e e) e)) (N 2417851639220530975866880 1 (N 2417851639220513896660992 57 (N 2417851639220376155717632 83 e e) e) (N 2417851639220582649692160 29 e e))) (N 2417851639221477848383488 67 (N 2417851639220995872522240 105 (N 2417851639220994932998144 70 (N 2417851639220720390635520 29 e e) e) (N 2417851639221064625553408 29 (N 2417851639221012012204032 3 e e) e)) (N 2417851639221494927589376 6 (N 2417851639221493988065280 7 (N 2417851639221493048541184 5 e e) e) (N 2417851639221527810932736 1 e e))))

private def nodes102 : Tab :=
  (N 2417851639222609773592576 6 (N 2417851639222166318219264 30 (N 2417851639221647700918272 1 (N 2417851639221546601414656 92 (N 2417851639221545661890560 36 e e) e) (N 2417851639222128737255424 3 (N 2417851639221684342358016 28 e e) e)) (N 2417851639222458879311872 1 (N 2417851639222455121215488 1 (N 2417851639222441800105984 65 e e) e) (N 2417851639222510553137152 31 e e))) (N 2417851639222647354556416 37 (N 2417851639222613531688960 7 (N 2417851639222611652640768 7 (N 2417851639222610713116672 8 e e) e) (N 2417851639222646415032320 33 (N 2417851639222644535984128 33 e e) e)) (N 2417851639222923775967232 29 (N 2417851639222919078346752 3 (N 2417851639222648294080512 126 e e) e) (N 2417851639223881151021056 3 e e))))

private def nodes103 : Tab :=
  (N 2417851639224846981791744 91 (N 2417851639224541435133952 1 (N 2417851639224379266564096 1 (N 2417851639224369703550976 99 (N 2417851639224362187358208 66 e e) e) (N 2417851639224438456582144 31 (N 2417851639224386782756864 1 e e) e)) (N 2417851639224844163219456 129 (N 2417851639224843223695360 88 (N 2417851639224576197525504 31 e e) e) (N 2417851639224845102743552 91 e e))) (N 2417851639224860302901248 70 (N 2417851639224850739888128 129 (N 2417851639224849800364032 35 (N 2417851639224847921315840 33 e e) e) (N 2417851639224851679412224 263 e e)) (N 2417851639224937629089792 1 (N 2417851639224920549883904 162 (N 2417851639224920432443392 105 e e) e) (N 2417851639224989302915072 29 e e))))

private def nodes104 : Tab :=
  (N 2417851639225471278776320 29 (N 2417851639225401468780544 129 (N 2417851639225342278762496 129 (N 2417851639225341339238400 86 (N 2417851639225127043858432 29 e e) e) (N 2417851639225393013063680 1 (N 2417851639225376101629952 1 e e) e)) (N 2417851639225402525745152 300 (N 2417851639225402408304640 195 (N 2417851639225401586221056 199 e e) e) (N 2417851639225418665426944 3 e e))) (N 2417851639225899701764096 5 (N 2417851639225882505117696 113 (N 2417851639225824254623744 82 (N 2417851639225822375575552 76 e e) e) (N 2417851639225884501606400 188 (N 2417851639225884384165888 121 e e) e)) (N 2417851639225934464155648 1 (N 2417851639225901580812288 6 (N 2417851639225900641288192 7 e e) e) (N 2417851639225951375589376 34 e e))))

private def nodes105 : Tab :=
  (N 2417851639226865532534784 1 (N 2417851639226784448249856 75 (N 2417851639226090995580928 28 (N 2417851639226054354141184 1 (N 2417851639225953254637568 92 e e) e) (N 2417851639226572971442176 30 (N 2417851639226535390478336 3 e e) e)) (N 2417851639226848335888384 119 (N 2417851639226844577792000 112 (N 2417851639226788206346240 80 e e) e) (N 2417851639226848453328896 184 e e))) (N 2417851639227051189207040 33 (N 2417851639227017366339584 8 (N 2417851639227016426815488 6 (N 2417851639226917206360064 31 e e) e) (N 2417851639227020184911872 7 (N 2417851639227018305863680 7 e e) e)) (N 2417851639227054947303424 126 (N 2417851639227054007779328 37 (N 2417851639227053068255232 33 e e) e) (N 2417851639227063629512704 70 e e))))

private def nodes106 : Tab :=
  (N 2417851639227325614129152 7 (N 2417851639227270182207488 36 (N 2417851639227140955701248 1 (N 2417851639227123876495360 229 (N 2417851639227123817775104 67 e e) e) (N 2417851639227265484587008 5 (N 2417851639227192629526528 29 e e) e)) (N 2417851639227300246978560 34 (N 2417851639227295608078336 7 (N 2417851639227295549358080 6 e e) e) (N 2417851639227317158412288 1 e e))) (N 2417851639227545605373952 129 (N 2417851639227330370469888 121 (N 2417851639227330311749632 92 (N 2417851639227325731569664 10 e e) e) (N 2417851639227544665849856 86 (N 2417851639227330429190144 121 e e) e)) (N 2417851639227604795392000 129 (N 2417851639227596339675136 1 (N 2417851639227579428241408 1 e e) e) (N 2417851639227604854112256 82 e e))))

private def nodes107 : Tab :=
  (N 2417851639228103967899648 7 (N 2417851639228027581235200 82 (N 2417851639227605852356608 421 (N 2417851639227605793636352 121 (N 2417851639227605734916096 195 e e) e) (N 2417851639227674605387776 29 (N 2417851639227621992038400 3 e e) e)) (N 2417851639228087828217856 269 (N 2417851639228087769497600 81 (N 2417851639228087710777344 121 e e) e) (N 2417851639228103028375552 5 e e))) (N 2417851639228156581249024 92 (N 2417851639228154702200832 34 (N 2417851639228137790767104 1 (N 2417851639228104907423744 6 e e) e) (N 2417851639228155641724928 36 e e)) (N 2417851639228225510440960 65 (N 2417851639228225422360576 105 (N 2417851639228165292818432 70 e e) e) (N 2417851639228225539801088 294 e e))))

private def nodes108 : Tab :=
  (N 2417851639228294292832256 155 (N 2417851639228264198701056 33 (N 2417851639228242619006976 8 (N 2417851639228242589646848 7 (N 2417851639228234133929984 37 e e) e) (N 2417851639228257680752640 8 (N 2417851639228257622032384 7 e e) e)) (N 2417851639228287804243968 11 (N 2417851639228287686803456 8 (N 2417851639228279231086592 33 e e) e) (N 2417851639228294263472128 126 e e))) (N 2417851639228397271384064 8 (N 2417851639228367147892736 5 (N 2417851639228294380912640 156 (N 2417851639228294322192384 154 e e) e) (N 2417851639228397242023936 1 (N 2417851639228371845513216 36 e e) e)) (N 2417851639228427277434880 7 (N 2417851639228418821718016 1 (N 2417851639228401910284288 34 e e) e) (N 2417851639228427394875392 10 e e))))

private def nodes109 : Tab :=
  (N 2417851639228707398221824 195 (N 2417851639228681091547136 1 (N 2417851639228432092495872 121 (N 2417851639228432033775616 152 (N 2417851639228432004415488 31 e e) e) (N 2417851639228647268679680 129 (N 2417851639228646329155584 86 e e) e)) (N 2417851639228706546778112 80 (N 2417851639228706458697728 129 (N 2417851639228698002980864 1 e e) e) (N 2417851639228706576138240 361 e e))) (N 2417851639228723625984000 91 (N 2417851639228708593598464 88 (N 2417851639228707515662336 540 (N 2417851639228707486302208 119 e e) e) (N 2417851639228716124471296 199 (N 2417851639228716109791232 129 e e) e)) (N 2417851639228738717089792 94 (N 2417851639228738658369536 91 (N 2417851639228723655344128 94 e e) e) (N 2417851639228746174562304 35 e e))))

private def nodes110 : Tab :=
  (N 2417851639228793435979776 1 (N 2417851639228776298053632 293 (N 2417851639228776239333376 263 (N 2417851639228768840581120 195 (N 2417851639228768723140608 129 e e) e) (N 2417851639228776268693504 292 (N 2417851639228776254013440 368 e e) e)) (N 2417851639228778388914176 6 (N 2417851639228776371453952 656 (N 2417851639228776356773888 362 e e) e) (N 2417851639228784965582848 37 e e))) (N 2417851639228838635896832 11 (N 2417851639228815030353920 33 (N 2417851639228808512405504 8 (N 2417851639228793450659840 9 e e) e) (N 2417851639228838518456320 8 (N 2417851639228830062739456 33 e e) e)) (N 2417851639228845124485120 186 (N 2417851639228845109805056 31 (N 2417851639228845095124992 126 e e) e) (N 2417851639228845153845248 154 e e))))

private def nodes111 : Tab :=
  (N 2417851639228982865428480 183 (N 2417851639228969653370880 1 (N 2417851639228948088356864 1 (N 2417851639228922677166080 36 (N 2417851639228917979545600 5 e e) e) (N 2417851639228952741937152 34 (N 2417851639228948103036928 9 e e) e)) (N 2417851639228982806708224 92 (N 2417851639228978226528256 10 (N 2417851639228978109087744 7 e e) e) (N 2417851639228982850748416 31 e e))) (N 2417851639228991540297728 279 (N 2417851639228991525617664 129 (N 2417851639228984009424896 88 (N 2417851639228982924148736 121 e e) e) (N 2417851639228991532957696 80 e e)) (N 2417851639229021590388736 35 (N 2417851639229014132916224 94 (N 2417851639228999071170560 94 e e) e) (N 2417851639229036622774272 33 e e))))

private def nodes112 : Tab :=
  (N 2417851639229053804740608 6 (N 2417851639229051713880064 293 (N 2417851639229051662499840 119 (N 2417851639229051655159808 263 (N 2417851639229044256407552 195 e e) e) (N 2417851639229051684519936 292 (N 2417851639229051669839872 487 e e) e)) (N 2417851639229051779940352 267 (N 2417851639229051772600320 362 (N 2417851639229051721220096 83 e e) e) (N 2417851639229051787280384 923 e e))) (N 2417851639229105478565888 33 (N 2417851639229068866486272 10 (N 2417851639229068859146240 1 (N 2417851639229060381409280 37 e e) e) (N 2417851639229090446180352 33 (N 2417851639229083928231936 8 e e) e)) (N 2417851639229120510951424 126 (N 2417851639229114051723264 11 (N 2417851639229113934282752 8 e e) e) (N 2417851639229120532971520 31 e e))))

private def nodes113 : Tab :=
  (N 2417851639229181846880256 129 (N 2417851639229129248210944 361 (N 2417851639229121717338112 88 (N 2417851639229120628391936 156 (N 2417851639229120569671680 154 e e) e) (N 2417851639229129244540928 82 (N 2417851639229129233530880 129 e e) e)) (N 2417851639229159298301952 35 (N 2417851639229151840829440 94 (N 2417851639229136779083776 94 e e) e) (N 2417851639229174330687488 33 e e))) (N 2417851639229189421793280 293 (N 2417851639229189374083072 121 (N 2417851639229189363073024 263 (N 2417851639229181964320768 195 e e) e) (N 2417851639229189392433152 292 (N 2417851639229189377753088 608 e e) e)) (N 2417851639229189491523584 352 (N 2417851639229189480513536 362 (N 2417851639229189462163456 83 e e) e) (N 2417851639229189495193600 1275 e e))))

private def nodes114 : Tab :=
  (N 2417851639229198085652480 342 (N 2417851639229193395372032 131 (N 2417851639229191508983808 127 (N 2417851639229190571294720 264 (N 2417851639229190569459712 176 e e) e) (N 2417851639229193388032000 126 (N 2417851639229191512653824 133 e e) e)) (N 2417851639229197146128384 172 (N 2417851639229196206604288 43 (N 2417851639229194327556096 41 e e) e) (N 2417851639229197160808448 258 e e))) (N 2417851639229204662321152 126 (N 2417851639229198092992512 378 (N 2417851639229198089322496 379 (N 2417851639229198087487488 471 e e) e) (N 2417851639229198102167552 832 (N 2417851639229198100332544 471 e e) e)) (N 2417851639229205631205376 190 (N 2417851639229205601845248 183 (N 2417851639229204691681280 131 e e) e) (N 2417851639229205633040384 284 e e))))

private def nodes115 : Tab :=
  (N 2417851639229223452803072 135 (N 2417851639229220692951040 192 (N 2417851639229219694706688 127 (N 2417851639229206574399488 151 (N 2417851639229206570729472 141 e e) e) (N 2417851639229220634230784 184 (N 2417851639229219753426944 133 e e) e)) (N 2417851639229221632475136 141 (N 2417851639229221573754880 134 (N 2417851639229220694786048 286 e e) e) (N 2417851639229221636145152 149 e e))) (N 2417851639229224998273024 264 (N 2417851639229224056913920 121 (N 2417851639229223518863360 151 (N 2417851639229223511523328 142 e e) e) (N 2417851639229224996438016 176 (N 2417851639229224392327168 41 e e) e)) (N 2417851639229227210899456 43 (N 2417851639229226271375360 39 (N 2417851639229225939632128 133 e e) e) (N 2417851639229227822350336 131 e e))))

private def nodes116 : Tab :=
  (N 2417851639229232514465792 471 (N 2417851639229231573106688 172 (N 2417851639229228157763584 184 (N 2417851639229228154093568 183 (N 2417851639229228152258560 185 e e) e) (N 2417851639229230633582592 43 (N 2417851639229228754534400 41 e e) e)) (N 2417851639229231923200000 43 (N 2417851639229231908519936 42 (N 2417851639229231587786752 258 e e) e) (N 2417851639229232512630784 342 e e))) (N 2417851639229239424712704 42 (N 2417851639229232527310848 471 (N 2417851639229232519970816 378 (N 2417851639229232516300800 379 e e) e) (N 2417851639229239118659584 131 (N 2417851639229232529145856 832 e e) e)) (N 2417851639229240060018688 284 (N 2417851639229240058183680 190 (N 2417851639229239454072832 43 e e) e) (N 2417851639229241001377792 151 e e))))

private def nodes117 : Tab :=
  (N 2417851639229244424388608 43 (N 2417851639229243153121280 133 (N 2417851639229242209927168 176 (N 2417851639229241605816320 41 (N 2417851639229241303760896 41 e e) e) (N 2417851639229242243284992 41 (N 2417851639229242211762176 264 e e) e)) (N 2417851639229243186479104 140 (N 2417851639229243184644096 140 (N 2417851639229243182809088 107 e e) e) (N 2417851639229243484864512 39 e e))) (N 2417851639229245367582720 183 (N 2417851639229245069197312 43 (N 2417851639229245061857280 42 (N 2417851639229245035839488 131 e e) e) (N 2417851639229245365747712 185 (N 2417851639229245363912704 150 e e) e)) (N 2417851639229247847071744 43 (N 2417851639229245968023552 41 (N 2417851639229245371252736 184 e e) e) (N 2417851639229248786595840 172 e e))))

private def nodes118 : Tab :=
  (N 2417851639229249876918272 264 (N 2417851639229249729789952 379 (N 2417851639229249136689152 43 (N 2417851639229248834633728 43 (N 2417851639229248819953664 42 e e) e) (N 2417851639229249727954944 471 (N 2417851639229249726119936 342 e e) e)) (N 2417851639229249742635008 832 (N 2417851639229249740800000 471 (N 2417851639229249733459968 378 e e) e) (N 2417851639229249759477760 176 e e))) (N 2417851639229250816442368 387 (N 2417851639229250212560896 41 (N 2417851639229249910505472 41 (N 2417851639229249877147648 385 e e) e) (N 2417851639229250700836864 387 (N 2417851639229250699001856 258 e e) e)) (N 2417851639229250818506752 846 (N 2417851639229250818277376 582 (N 2417851639229250816671744 563 e e) e) (N 2417851639229250850029568 41 e e))))

private def nodes119 : Tab :=
  (N 2417851639229253524914176 190 (N 2417851639229251791388672 140 (N 2417851639229251759636480 286 (N 2417851639229251755966464 275 (N 2417851639229251642195968 192 e e) e) (N 2417851639229251789553664 107 (N 2417851639229251759865856 419 e e) e)) (N 2417851639229253031133184 43 (N 2417851639229252091609088 39 (N 2417851639229251793223680 140 e e) e) (N 2417851639229253517574144 183 e e))) (N 2417851639229253970657280 150 (N 2417851639229253642584064 415 (N 2417851639229253642354688 284 (N 2417851639229253635014656 274 e e) e) (N 2417851639229253675941888 43 e e)) (N 2417851639229253977997312 184 (N 2417851639229253974327296 183 (N 2417851639229253972492288 185 e e) e) (N 2417851639229254062850048 176 e e))))

private def nodes120 : Tab :=
  (N 2417851639229255120044032 755 (N 2417851639229254574538752 140 (N 2417851639229254457098240 107 (N 2417851639229254213877760 41 (N 2417851639229254180519936 518 e e) e) (N 2417851639229254515933184 181 (N 2417851639229254515818496 140 e e) e)) (N 2417851639229255004209152 387 (N 2417851639229255002374144 258 (N 2417851639229254574768128 181 e e) e) (N 2417851639229255119929344 192 e e))) (N 2417851639229256063238144 568 (N 2417851639229255153401856 41 (N 2417851639229255121879040 1132 (N 2417851639229255121764352 286 e e) e) (N 2417851639229256063123456 149 (N 2417851639229255945568256 192 e e) e)) (N 2417851639229256096595968 140 (N 2417851639229256094760960 140 (N 2417851639229256092925952 107 e e) e) (N 2417851639229256214536192 176 e e))))

private def nodes121 : Tab :=
  (N 2417851639229256667619328 224 (N 2417851639229256394981376 222 (N 2417851639229256365506560 184 (N 2417851639229256336146432 150 (N 2417851639229256332206080 649 e e) e) (N 2417851639229256394866688 183 (N 2417851639229256365563904 225 e e) e)) (N 2417851639229256608784384 107 (N 2417851639229256453816320 228 (N 2417851639229256453586944 185 e e) e) (N 2417851639229256667561984 43 e e))) (N 2417851639229257273507840 284 (N 2417851639229257155895296 387 (N 2417851639229257154060288 258 (N 2417851639229256726454272 181 e e) e) (N 2417851639229257271730176 945 (N 2417851639229257271672832 190 e e) e)) (N 2417851639229257290350592 471 (N 2417851639229257275670528 342 (N 2417851639229257273565184 1416 e e) e) (N 2417851639229257290379264 647 e e))))

private def nodes122 : Tab :=
  (N 2417851639229257441406976 268 (N 2417851639229257407791104 832 (N 2417851639229257334505472 422 (N 2417851639229257334390784 379 (N 2417851639229257305088000 419 e e) e) (N 2417851639229257393340416 643 (N 2417851639229257393111040 471 e e) e)) (N 2417851639229257411989504 150 (N 2417851639229257408049152 1739 (N 2417851639229257408020480 1090 e e) e) (N 2417851639229257441378304 43 e e))) (N 2417851639229257802297344 181 (N 2417851639229257684627456 107 (N 2417851639229257529659392 228 (N 2417851639229257470824448 222 e e) e) (N 2417851639229257743462400 267 (N 2417851639229257743433728 43 e e) e)) (N 2417851639229257828300800 837 (N 2417851639229257828286464 190 (N 2417851639229257813592064 342 e e) e) (N 2417851639229257843009536 419 e e))))

private def nodes123 : Tab :=
  (N 2417851639229258097254400 192 (N 2417851639229257979314176 43 (N 2417851639229257945956352 566 (N 2417851639229257945841664 151 (N 2417851639229257931261952 643 e e) e) (N 2417851639229257949911040 150 (N 2417851639229257945970688 2305 e e) e)) (N 2417851639229258067580928 228 (N 2417851639229258008745984 222 (N 2417851639229257979328512 311 e e) e) (N 2417851639229258082552832 342 e e))) (N 2417851639229258214866944 151 (N 2417851639229258141387776 422 (N 2417851639229258111970304 419 (N 2417851639229258097261568 1029 e e) e) (N 2417851639229258200222720 643 e e)) (N 2417851639229258215194624 783 (N 2417851639229258214931456 3024 (N 2417851639229258214924288 719 e e) e) (N 2417851639229258217029632 1046 e e))))

private def nodes124 : Tab :=
  (N 2417851639229258244612096 982 (N 2417851639229258229903360 1236 (N 2417851639229258222534656 875 (N 2417851639229258218871808 1059 (N 2417851639229258218864640 909 e e) e) (N 2417851639229258229874688 978 (N 2417851639229258222548992 982 e e) e)) (N 2417851639229258231741952 3002 (N 2417851639229258231738368 1973 (N 2417851639229258231709696 1586 e e) e) (N 2417851639229258244554752 875 e e))) (N 2417851639229258248289280 1543 (N 2417851639229258246450688 1726 (N 2417851639229258246447104 1307 (N 2417851639229258246389760 1167 e e) e) (N 2417851639229258248282112 1232 (N 2417851639229258248224768 1092 e e) e)) (N 2417851639229258275749888 1202 (N 2417851639229258274029568 1059 (N 2417851639229258273914880 909 e e) e) (N 2417851639229258275864576 1387 e e))))

private def nodes125 : Tab :=
  (N 2417851639229258297143552 1236 (N 2417851639229258281383936 1543 (N 2417851639229258277706752 1468 (N 2417851639229258277699584 1246 (N 2417851639229258277584896 1063 e e) e) (N 2417851639229258281369600 1276 (N 2417851639229258281254912 1092 e e) e)) (N 2417851639229258286112000 1059 (N 2417851639229258284273408 1388 (N 2417851639229258282434816 783 e e) e) (N 2417851639229258289789184 982 e e))) (N 2417851639229258317893504 1388 (N 2417851639229258313690880 1726 (N 2417851639229258311852288 982 (N 2417851639229258298982144 3002 e e) e) (N 2417851639229258316054912 783 (N 2417851639229258315529472 1543 e e) e)) (N 2417851639229258330763648 1236 (N 2417851639229258323409280 982 (N 2417851639229258319732096 1059 e e) e) (N 2417851639229258332602240 3002 e e))))

private def nodes126 : Tab :=
  (N 2417851639229258339975168 1167 (N 2417851639229258334703552 3910 (N 2417851639229258334470144 1408 (N 2417851639229258332864960 2171 (N 2417851639229258332864512 1388 e e) e) (N 2417851639229258334703104 2522 (N 2417851639229258334699520 1879 e e) e)) (N 2417851639229258336541696 1809 (N 2417851639229258336534528 1581 (N 2417851639229258336305152 1202 e e) e) (N 2417851639229258336542144 2868 e e))) (N 2417851639229258343108352 1809 (N 2417851639229258340219328 2708 (N 2417851639229258340218880 1726 (N 2417851639229258340204544 1545 e e) e) (N 2417851639229258341269984 3230 (N 2417851639229258341269760 1059 e e) e)) (N 2417851639229258344947168 4336 (N 2417851639229258344946944 1468 (N 2417851639229258343108576 5719 e e) e) (N 2417851639229258345472384 982 e e))))

private def nodes127 : Tab :=
  (N 2417851639229258349149568 1543 (N 2417851639229258347573696 4238 (N 2417851639229258347315200 1586 (N 2417851639229258347311088 7445 (N 2417851639229258347310976 1726 e e) e) (N 2417851639229258347573248 3002 (N 2417851639229258347544576 2057 e e) e)) (N 2417851639229258348624352 4251 (N 2417851639229258348624128 1543 (N 2417851639229258347573752 8450 e e) e) (N 2417851639229258348624380 12701 e e))) (N 2417851639229258349408256 5109 (N 2417851639229258349150208 2861 (N 2417851639229258349149694 18580 (N 2417851639229258349149680 5879 e e) e) (N 2417851639229258349379584 3693 e e)) (N 2417851639229258349412344 18580 (N 2417851639229258349412288 11135 (N 2417851639229258349411840 8133 e e) e) (N 2417851639229258349412351 37160 e e))))

private def cert : Tab :=
  (N 2417851360587723103535104 1 (N 2416938525397609726607360 0 (N 2375858491036587010293760 1 (N 2096096611566588709044224 0 (N 1476260646416846424113152 1 (N 1057810092162800527867904 1 (N 330565653800875164958720 0 nodes0 nodes1) (N 1244412743526427924627456 1 nodes2 nodes3)) (N 1872422922143832754618368 0 (N 1755419836170311496105984 0 nodes4 nodes5) (N 1960964987854629388681216 0 nodes6 nodes7))) (N 2285357899919839494930432 0 (N 2189435983658054433374208 0 (N 2149322385748268406538240 0 nodes8 nodes9) (N 2266176744847695381790720 0 nodes10 nodes11)) (N 2344807432613763104112640 1 (N 2309017578576628905148416 0 nodes12 nodes13) (N 2356608737134918789758976 0 nodes14 nodes15)))) (N 2412859489114310702006272 0 (N 2401581683013840562814976 0 (N 2386935040276909216759808 0 (N 2382138742702556657483776 1 nodes16 nodes17) (N 2396531670650880459276288 0 nodes18 nodes19)) (N 2408122711112633471205376 0 (N 2403652762381678687551488 2 nodes20 nodes21) (N 2411049690582454103965696 1 nodes22 nodes23))) (N 2415518126103934091132928 0 (N 2413711353991027086065664 2 (N 2413119508942396564963328 3 nodes24 nodes25) (N 2414937053665612240257024 0 nodes26 nodes27)) (N 2416551143772061826023424 0 (N 2415947021910847092948992 0 nodes28 nodes29) (N 2416742668353415011106816 2 nodes30 nodes31))))) (N 2417837343889247401148416 1 (N 2417722249686064088219648 5 (N 2417550859572744969781248 0 (N 2417324875698842959347712 0 (N 2417217536905324210946048 0 nodes32 nodes33) (N 2417400975273546452303872 0 nodes34 nodes35)) (N 2417629836947610352484352 2 (N 2417591096983615711477760 0 nodes36 nodes37) (N 2417703636308804165959680 1 nodes38 nodes39))) (N 2417808987888987337129984 0 (N 2417778863029604879171584 3 (N 2417767202928694640246784 0 nodes40 nodes41) (N 2417789237634296480530432 0 nodes42 nodes43)) (N 2417823899166616072486912 10 (N 2417816839492725192523776 1 nodes44 nodes45) (N 2417831121251568514498560 1 nodes46 nodes47)))) (N 2417849473270516467892224 3 (N 2417844937873012822114304 0 (N 2417842395309548194758656 1 (N 2417841876621534861197312 2 nodes48 nodes49) (N 2417843551995780615110656 1 nodes50 nodes51)) (N 2417847668303432217788416 1 (N 2417847036568031362809856 1 nodes52 nodes53) (N 2417849099199068512452608 1 nodes54 nodes55))) (N 2417850767892681615998976 0 (N 2417850481830542394261504 6 (N 2417849856788968329183232 1 nodes56 nodes57) (N 2417850619304680238350336 1 nodes58 nodes59)) (N 2417851133821146456129536 5 (N 2417851061128034697347072 1 nodes60 nodes61) (N 2417851291350376390852608 0 nodes62 nodes63)))))) (N 2417851639187253569257472 30 (N 2417851634679651032367104 1 (N 2417851604399066443677696 2 (N 2417851523015827095814144 1 (N 2417851485687957088632832 1 (N 2417851405606127191195648 3 nodes64 nodes65) (N 2417851504965694458429440 1 nodes66 nodes67)) (N 2417851580144802007613440 1 (N 2417851565765938695372800 4 nodes68 nodes69) (N 2417851585080234826792960 27 nodes70 nodes71))) (N 2417851625409977736232960 41 (N 2417851621160296575401984 14 (N 2417851617231191773544448 2 nodes72 nodes73) (N 2417851622448718044725248 2 nodes74 nodes75)) (N 2417851631312774629425152 5 (N 2417851629605095632535552 39 nodes76 nodes77) (N 2417851632459668336410624 2 nodes78 nodes79)))) (N 2417851638700399698903040 31 (N 2417851637509630753505280 4 (N 2417851636722423377690624 23 (N 2417851635280843374592000 5 nodes80 nodes81) (N 2417851637135822569865216 1 nodes82 nodes83)) (N 2417851638242103066099712 5 (N 2417851638083318125166592 6 nodes84 nodes85) (N 2417851638559428134830080 1 nodes86 nodes87))) (N 2417851639046244424220672 1 (N 2417851638946690303524864 41 (N 2417851638788371366543360 1 nodes88 nodes89) (N 2417851638982425505169408 86 nodes90 nodes91)) (N 2417851639123468473073664 68 (N 2417851639108037729320960 2 nodes92 nodes93) (N 2417851639161230630846464 29 nodes94 nodes95))))) (N 2417851639229044138967040 129 (N 2417851639225092281466880 1 (N 2417851639213798346194944 7 (N 2417851639197441231683584 3 (N 2417851639193971166543872 41 nodes96 nodes97) (N 2417851639209948176449536 76 nodes98 nodes99)) (N 2417851639221544722366464 34 (N 2417851639216038372966400 263 nodes100 nodes101) (N 2417851639223887727689728 30 nodes102 nodes103))) (N 2417851639228227557261312 6 (N 2417851639227123759054848 105 (N 2417851639225952315113472 36 nodes104 nodes105) (N 2417851639227604912832512 281 nodes106 nodes107)) (N 2417851639228761206947840 33 (N 2417851639228431975055360 92 nodes108 nodes109) (N 2417851639228845212565504 156 nodes110 nodes111)))) (N 2417851639229254180405248 133 (N 2417851639229228150423552 150 (N 2417851639229189629935616 121 (N 2417851639229120540311552 217 nodes112 nodes113) (N 2417851639229206541369344 135 nodes114 nodes115)) (N 2417851639229248801275904 258 (N 2417851639229241270403072 121 nodes116 nodes117) (N 2417851639229251638525952 184 nodes118 nodes119))) (N 2417851639229258217033216 1388 (N 2417851639229257305030656 378 (N 2417851639229256332148736 131 nodes120 nodes121) (N 2417851639229257872427008 422 nodes122 nodes123)) (N 2417851639229258332635136 1046 (N 2417851639229258275868160 1809 nodes124 nodes125) (N 2417851639229258345472496 4212 nodes126 nodes127)))))))

set_option maxRecDepth 4096 in
private theorem certificate_ok : checks 9 cert cert := by decide +kernel

theorem a_three : a 3 = 37160 := by
  rw [a_three_eq]
  exact check_sound 3 cert certificate_ok (by decide +kernel)

end TrimerExact
end

section

open Filter Topology Asymptotics
namespace SquareEntropy

theorem identify_quadratic_base {a : ℕ → ℕ} (ha : ∀ n, 0 < a n)
    {h α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hh : Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)^2) atTop (𝓝 h))
    (hab : (fun n : ℕ => (a n : ℝ)) ~[atTop] (fun n => α * β^n * γ^(n^2))) :
    γ = Real.exp h := by
  have hn : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  have hr := (isEquivalent_iff_tendsto_one (Eventually.of_forall (fun n : ℕ =>
    (show α * β^n * γ^(n^2) ≠ 0 by positivity)))).mp hab
  have hrlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
  rw [Real.log_one] at hrlog
  have hlim := (((hrlog.mul (hn.pow 2)).add ((hn.pow 2).const_mul (Real.log α))).add
    (hn.const_mul (Real.log β))).add (tendsto_const_nhds (x := Real.log γ))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_add] at hlim
  have he : Tendsto (fun n : ℕ => Real.log (a n) / (n : ℝ)^2) atTop (𝓝 (Real.log γ)) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn0
    have hn' : (n : ℝ) ≠ 0 := by positivity
    change Real.log ((a n : ℝ) / (α * β^n * γ^(n^2))) * (n:ℝ)⁻¹^2 +
      Real.log α * (n:ℝ)⁻¹^2 + Real.log β * (n:ℝ)⁻¹ + Real.log γ = _
    rw [Real.log_div (by exact_mod_cast (ha n).ne') (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul hα.ne' (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    field_simp
    ring
  rw [tendsto_nhds_unique hh he, Real.exp_log hγ]

end SquareEntropy
end

open OMA.S_oeis_a139772 Filter Topology

theorem OMA.solution : OMA.R_oeis_a139772_R1.H1 := by
  have hpos (n : ℕ) : 0 < a n :=
    lt_of_lt_of_le (pow_pos (by rw [TrimerExact.a_three]; decide : 0 < a 3) _)
      (TrimerBlocks.blocks (N := n) (m := 3) (by decide))
  have he := SquareEntropy.tendsto_density hpos tiling_upper_eight
    (fun m N hm => TrimerBlocks.blocks (N := N) (m := m) hm)
  have H : SquareEntropy.density a 3 ≤ SquareEntropy.entropy a := by
    exact le_csSup (SquareEntropy.bounded hpos tiling_upper_eight)
      (show SquareEntropy.density a 3 ∈ SquareEntropy.density a '' Set.Ioi 0 from
        ⟨3, by decide, rfl⟩)
  refine ⟨fun n => ⟨hpos n, tiling_upper_eight n⟩, TrimerExact.a_three, ?_, he, ?_⟩
  · change Real.log (a 3) / (3:ℝ)^2 ≤ _ at H
    rw [TrimerExact.a_three,show (3:ℝ)^2 = 9 by norm_num] at H
    exact H
  · intro α β γ hα hβ hγ hab
    exact SquareEntropy.identify_quadratic_base hpos hα hβ hγ he hab
