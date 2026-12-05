import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1

/-!
# Macroscopic Schur triples among popular translations

At a failed common threshold, colour each positive translation by a witnessing
short spacing. A monochromatic triangle in two-parameter quadratic grids gives
quadratically many pairs of long translations whose two entries and their sum
are all popular for the same spacing. The corresponding overlap triples inject
into equal-three-sum sextuples with restricted gaps.

This refines the high-density case of @scott-cmd11's reduction #47258 and uses
the parallel-triple formulation of #43300. The classical four-colour triangle recurrence 2, 3, 6, 17, 66 fixes the
macroscopic cutoff at 17,556. The growing scales complement the
fixed-shift obstructions of @cbastean (desk note 247811) and @pmcao (250013).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R1

open scoped Classical

open Finset

/-- Choose the least vertex, find a large colour class among its neighbours,
and eliminate that colour unless it already makes a triangle. -/
private theorem triangle {c : ℕ → ℕ → ℕ} (cap : ℕ) (N : ℕ → ℕ) (hbase : 2 ≤ N 0)
    (hpos : ∀ t, 0 < N t)
    (hstep : ∀ t, t < cap → (t+1)*(N t - 1) + 2 ≤ N (t+1)) :
    ∀ t (C V : Finset ℕ), C.card = t → t ≤ cap →
      N t ≤ V.card →
      (∀ i ∈ V, ∀ j ∈ V, i < j → c i j ∈ C) →
      ∃ i ∈ V, ∃ j ∈ V, ∃ k ∈ V, i < j ∧ j < k ∧
        c i j = c j k ∧ c i j = c i k := by
  classical
  intro t
  induction t with
  | zero =>
    intro C V hC _ hV hcol
    have hlarge : 1 < V.card := hbase.trans hV
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlarge
    have empty : C = ∅ := Finset.card_eq_zero.mp hC
    rcases lt_or_gt_of_ne hij with h | h
    · simpa [empty] using hcol i hi j hj h
    · simpa [empty] using hcol j hj i hi h
  | succ t ih =>
    intro C V hC ht hV hcol
    have lower := (hstep t (by omega)).trans hV
    have hcount : (t+1)*(N t-1) + 2 ≤ V.card := lower
    have Vne : V.Nonempty := Finset.card_pos.mp (by omega)
    let i := V.min' Vne
    have hi : i ∈ V := V.min'_mem Vne
    let W := V.erase i
    have hW : W.card = V.card - 1 := card_erase_of_mem hi
    have hWmem {j : ℕ} (hj : j ∈ W) : j ∈ V ∧ i < j := by
      have hm := Finset.mem_erase.mp hj
      have hle : i ≤ j := V.min'_le j hm.2
      exact ⟨hm.2, lt_of_le_of_ne hle (Ne.symm hm.1)⟩
    have hmaps : ∀ j ∈ W, c i j ∈ C := fun j hj => hcol i hi j (hWmem hj).1 (hWmem hj).2
    have big : C.card * (N t-1) < W.card := by rw [hC,hW]; omega
    obtain ⟨a, ha, hU'⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps big
    have hU : N t ≤ (W.filter (fun j => c i j = a)).card := by have := hpos t; omega
    let U := W.filter (fun j => c i j = a)
    have hUm {j : ℕ} (hj : j ∈ U) := Finset.mem_filter.mp hj
    by_cases hex : ∃ j ∈ U, ∃ k ∈ U, j < k ∧ c j k = a
    · obtain ⟨j, hj, k, hk, hjk, he⟩ := hex
      obtain ⟨hjW,hjcol⟩ := hUm hj
      obtain ⟨hkW,hkcol⟩ := hUm hk
      exact ⟨i,hi,j,(hWmem hjW).1,k,(hWmem hkW).1,(hWmem hjW).2,hjk,
        hjcol.trans he.symm, hjcol.trans hkcol.symm⟩
    · have newcols : ∀ j ∈ U, ∀ k ∈ U, j < k → c j k ∈ C.erase a := by
        intro j hj k hk hjk
        exact Finset.mem_erase.mpr ⟨fun hjkcol => hex ⟨j,hj,k,hk,hjk,hjkcol⟩,
          hcol j (hWmem (hUm hj).1).1 k (hWmem (hUm hk).1).1 hjk⟩
      obtain ⟨x,hx,y,hy,z,hz,rest⟩ := ih (C.erase a) U
        (by rw [card_erase_of_mem ha,hC]; omega) (by omega) hU newcols
      exact ⟨x,(hWmem (hUm hx).1).1,y,(hWmem (hUm hy).1).1,z,(hWmem (hUm hz).1).1,rest⟩

/-- An explicit finite four-colour Ramsey bound sufficient for the grid argument. -/
theorem grid_triangle (c : ℕ → ℕ → ℕ)
    (hc : ∀ i < 66, ∀ j < 66, i < j → c i j < 4) :
    ∃ i < 66, ∃ j < 66, ∃ k < 66, i < j ∧ j < k ∧
      c i j = c j k ∧ c i j = c i k := by
  let N : ℕ → ℕ := fun t => match t with
    | 0 => 2
    | 1 => 3
    | 2 => 6
    | 3 => 17
    | _ => 66
  have hpos : ∀ t, 0 < N t := by
    intro t
    by_cases ht : t < 4
    · interval_cases t <;> decide
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ t)
      simp [N,Nat.add_comm 4 u]
  have hstep : ∀ t, t < 4 → (t+1)*(N t-1)+2 ≤ N (t+1) := by
    intro t ht
    interval_cases t <;> decide
  simpa only [mem_range] using triangle (c := c) 4 N (by decide) hpos hstep 4
    (range 4) (range 66) (by simp) le_rfl (by rw [card_range]; decide)
    (by simpa only [mem_range] using hc)

private theorem gap_add {i j k a b : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j a b + (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) j k a b = (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i k a b := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hij
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hjk
  simp only [show i+u-i = u by omega,
    show i+u+v-(i+u) = v by omega,show i+u+v-i = u+v by omega]
  ring

/-- Two consecutive gaps determine both coefficients. The two secant slopes
i+j and j+k are different, so the change of variables has nonzero determinant. -/
private theorem gap_injective {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    Function.Injective (fun p : ℕ × ℕ => ((fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2, (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) j k p.1 p.2)) := by
  rintro ⟨a,b⟩ ⟨a',b'⟩ h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  change (j-i)*(a+(i+j)*b) = (j-i)*(a'+(i+j)*b') at h1
  change (k-j)*(a+(j+k)*b) = (k-j)*(a'+(j+k)*b') at h2
  have he1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j-i) h1
  have he2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k-j) h2
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (hij.trans hjk).le
  have hv0 : 0 < v := by omega
  rw [hv] at he2
  have hmul : v*b = v*b' := by
    ring_nf at he1 he2 ⊢
    omega
  have hb := Nat.eq_of_mul_eq_mul_left hv0 hmul
  subst b'
  exact Prod.ext (by dsimp; omega) rfl


private theorem maximal_fiber {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (f : α → β) (hne : T.Nonempty)
    (maps : ∀ x ∈ S, f x ∈ T) :
    ∃ y ∈ T, S.card ≤ T.card * (S.filter (fun x => f x = y)).card := by
  classical
  obtain ⟨y,hy,hmax⟩ := T.exists_max_image (fun b => (S.filter (fun x => f x=b)).card) hne
  refine ⟨y,hy,?_⟩
  calc S.card = ∑ b ∈ T, (S.filter (fun x => f x=b)).card := card_eq_sum_card_fiberwise maps
    _ ≤ ∑ _b ∈ T, (S.filter (fun x => f x=y)).card := sum_le_sum hmax
    _ = _ := by simp

/-- The constants are deliberately explicit so the statement works on any
finite interval. The last four factors count the vertex triples and colours. -/
private theorem many_schur (R : ℕ) (hR : 0 < R)
    (ramsey : ∀ c : ℕ → ℕ → ℕ, (∀ i < R, ∀ j < R, i < j → c i j < 4) →
      ∃ i < R, ∃ j < R, ∃ k < R, i < j ∧ j < k ∧ c i j = c j k ∧ c i j = c i k)
    {P : ℕ → ℕ → Prop} {L Q : ℕ}
    (hscale : (R * (1+2*R)*2) * L ≤ Q)
    (hcover : ∀ d, 0 < d → d ≤ Q → ∃ s < 4, P s d) :
    ∃ s < 4, L^2 ≤ (R^3*4) * ((fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) P s L Q).card := by
  classical
  let V := Icc (L+1) (2*L)
  let S := V ×ˢ V
  let T := range R ×ˢ (range R ×ˢ (range R ×ˢ range 4))
  let admissible (p : ℕ × ℕ) (t : ℕ × ℕ × ℕ × ℕ) :=
    t ∈ T ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧
    ((fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) t.1 t.2.1 p.1 p.2, (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) t.2.1 t.2.2.1 p.1 p.2) ∈
      (fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) P t.2.2.2 L Q
  have ex (p : ℕ × ℕ) (hp : p ∈ S) : ∃ t, admissible p t := by
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨ha1,ha2⟩ := mem_Icc.mp ha
    obtain ⟨_,hb2⟩ := mem_Icc.mp hb
    have bounds {i j : ℕ} (hi : i < R) (hj : j < R) (hij : i < j) :
        L < (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2 ∧ (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2 ≤ Q := by
      have hpos : 1 ≤ j-i := by omega
      have hlo : p.1 ≤ (j-i)*(p.1+(i+j)*p.2) :=
        (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hpos)
      have h1 : j-i ≤ R := by omega
      have h2 : i+j ≤ 2*R := by omega
      have hub : (j-i)*(p.1+(i+j)*p.2) ≤ R*(2*L+(2*R)*(2*L)) :=
        Nat.mul_le_mul h1 (Nat.add_le_add ha2 (Nat.mul_le_mul h2 hb2))
      have hbound : R*(2*L+(2*R)*(2*L)) = (R*(1+2*R)*2)*L := by ring
      exact ⟨lt_of_lt_of_le (by omega) hlo,hub.trans (hbound.trans_le hscale)⟩
    let c (i j : ℕ) := if h : i < R ∧ j < R ∧ i < j then
      Classical.choose (hcover ((fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2) (by have := (bounds h.1 h.2.1 h.2.2).1; omega)
        (bounds h.1 h.2.1 h.2.2).2) else 0
    have col {i j : ℕ} (hi : i < R) (hj : j < R) (hij : i < j) :
        c i j < 4 ∧ P (c i j) ((fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2) := by
      dsimp only [c]
      rw [dif_pos ⟨hi,hj,hij⟩]
      exact Classical.choose_spec (hcover ((fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2)
        (by have := (bounds hi hj hij).1; omega) (bounds hi hj hij).2)
    obtain ⟨i,hi,j,hj,k,hk,hij,hjk,hc1,hc2⟩ :=
      ramsey c (fun _ hi _ hj hij => (col hi hj hij).1)
    have cij := col hi hj hij
    have cjk := col hj hk hjk
    have cik := col hi hk (hij.trans hjk)
    refine ⟨(i,j,k,c i j), ?_⟩
    refine ⟨by simpa [T] using And.intro hi (And.intro hj (And.intro hk cij.1)),hij,hjk,?_⟩
    have b1 := bounds hi hj hij
    have b2 := bounds hj hk hjk
    have b3 := bounds hi hk (hij.trans hjk)
    rw [mem_filter]
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨b1.1,b1.2⟩,mem_Icc.mpr ⟨b2.1,b2.2⟩⟩,?_⟩
    change (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) i j p.1 p.2 + (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) j k p.1 p.2 ≤ Q ∧ P (c i j) _ ∧ P (c i j) _ ∧ P (c i j) _
    rw [gap_add hij.le hjk.le]
    exact ⟨b3.2,cij.2,hc1 ▸ cjk.2,hc2 ▸ cik.2⟩
  let f (p : ℕ × ℕ) := if h : p ∈ S then Classical.choose (ex p h) else (0,0,0,0)
  have fgood (p : ℕ × ℕ) (hp : p ∈ S) : admissible p (f p) := by
    dsimp only [f]
    rw [dif_pos hp]
    exact Classical.choose_spec _
  have Tne : T.Nonempty := ⟨(0,0,0,0),by simp only [T,mem_product,mem_range]; exact ⟨hR,hR,hR,by decide⟩⟩
  have fmem (p : ℕ × ℕ) (hp : p ∈ S) : f p ∈ T := by
    have had := fgood p hp
    unfold admissible at had
    exact had.left
  obtain ⟨t,ht,hsize⟩ := maximal_fiber S T f Tne fmem
  obtain ⟨hi,hj,hk,hs⟩ : t.1 < R ∧ t.2.1 < R ∧ t.2.2.1 < R ∧ t.2.2.2 < 4 := by
    simpa [T] using ht
  have cardinal : (S.filter (fun p => f p=t)).card ≤ ((fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) P t.2.2.2 L Q).card := by
    by_cases he : (S.filter (fun p => f p=t)).Nonempty
    · obtain ⟨p,hp⟩ := he
      have ha := fgood p (mem_filter.mp hp).1
      rw [(mem_filter.mp hp).2] at ha
      apply Finset.card_le_card_of_injOn
        (fun p : ℕ × ℕ => ((fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) t.1 t.2.1 p.1 p.2, (fun (i j a b : ℕ) => (j-i) * (a+(i+j)*b)) t.2.1 t.2.2.1 p.1 p.2))
      · intro z hz
        have hzg := fgood z (mem_filter.mp hz).1
        rw [(mem_filter.mp hz).2] at hzg
        exact hzg.2.2.2
      · exact (gap_injective ha.2.1 ha.2.2.1).injOn
    · simp [Finset.not_nonempty_iff_eq_empty.mp he]
  have hSc : S.card = L^2 := by simp [S,V,Nat.card_Icc,pow_two,show 2*L-L=L by omega]
  have hTc : T.card = R^3*4 := by simp only [T,card_product,card_range]; ring
  rw [hSc,hTc] at hsize
  exact ⟨t.2.2.2,hs,hsize.trans (Nat.mul_le_mul_left _ cardinal)⟩


/-- At least a fixed quadratic number of Schur pairs, even with both gaps
bounded below by a fixed fraction of the original interval. -/
theorem popular_schur {P : ℕ → ℕ → Prop} {L Q : ℕ}
    (hscale : (66*(1+2*66)*2)*L ≤ Q)
    (hcover : ∀ d, 0 < d → d ≤ Q → ∃ s < 4, P s d) :
    ∃ s < 4, L^2 ≤ (66^3*4)*((fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) P s L Q).card :=
  many_schur 66 (by decide) grid_triangle hscale hcover



theorem overlaps_starts (A : Finset ℕ) (s d : ℕ) :
    (fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A s) d = A.filter (fun x =>
      x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A) := by
  ext x
  simp only [mem_filter]
  tauto


/-- Each pair of popular displacements chooses three overlap starts independently.
Their six endpoints have an equal triple sum, and recover every input exactly. -/
theorem energy_of_pairs {T : Finset ℕ} {L Q K : ℕ} (E : Finset (ℕ × ℕ))
    (he : ∀ p ∈ E, L < p.1 ∧ L < p.2 ∧ p.1+p.2 ≤ Q ∧
      K ≤ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T p.1).card ∧ K ≤ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T p.2).card ∧ K ≤ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T (p.1+p.2)).card) :
    E.card * K^3 ≤ ((fun (T : Finset ℕ) (L Q : ℕ) =>
  ((T ×ˢ (T ×ˢ T)) ×ˢ (T ×ˢ (T ×ˢ T))).filter
    (fun z => z.1.1 + z.1.2.1 + z.1.2.2 = z.2.1 + z.2.2.1 + z.2.2.2 ∧
      z.2.1 + L < z.1.1 ∧ z.2.2.1 + L < z.1.2.1 ∧
      z.2.2.2 ≤ z.1.2.2 + Q)) T L Q).card := by
  classical
  let origins (p : ℕ × ℕ) := (fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T p.1 ×ˢ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T p.2 ×ˢ (fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T (p.1+p.2))
  have sizes (p : ℕ × ℕ) (hp : p ∈ E) : K^3 ≤ (origins p).card := by
    obtain ⟨_,_,_,h1,h2,h3⟩ := he p hp
    simpa only [origins,card_product,show K^3=K*(K*K) by ring] using
      Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
  calc E.card * K^3 = ∑ _ ∈ E, K^3 := by simp
    _ ≤ ∑ p ∈ E, (origins p).card := sum_le_sum sizes
    _ = (E.sigma origins).card := (Finset.card_sigma _ _).symm
    _ ≤ ((fun (T : Finset ℕ) (L Q : ℕ) =>
  ((T ×ˢ (T ×ˢ T)) ×ˢ (T ×ˢ (T ×ˢ T))).filter
    (fun z => z.1.1 + z.1.2.1 + z.1.2.2 = z.2.1 + z.2.2.1 + z.2.2.2 ∧
      z.2.1 + L < z.1.1 ∧ z.2.2.1 + L < z.1.2.1 ∧
      z.2.2.2 ≤ z.1.2.2 + Q)) T L Q).card := by
      let code (v : (p : ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
        ((v.2.1+v.1.1,v.2.2.1+v.1.2,v.2.2.2),
          (v.2.1,v.2.2.1,v.2.2.2+(v.1.1+v.1.2)))
      apply Finset.card_le_card_of_injOn code
      · rintro ⟨⟨d,e⟩,x,y,z⟩ hv
        obtain ⟨hde,hxyz⟩ := mem_sigma.mp hv
        obtain ⟨h1,h2,h3⟩ := (show x∈(fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T d ∧ y∈(fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T e ∧ z∈(fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) T (d+e)
          by simpa [origins] using hxyz)
        obtain ⟨hx,hxd⟩ := mem_filter.mp h1
        obtain ⟨hy,hye⟩ := mem_filter.mp h2
        obtain ⟨hz,hzde⟩ := mem_filter.mp h3
        obtain ⟨hd,he',hlim,_⟩ := he (d,e) hde
        change L < d at hd
        change L < e at he'
        change d+e ≤ Q at hlim
        change ((x+d,y+e,z),(x,y,z+(d+e))) ∈ (fun (T : Finset ℕ) (L Q : ℕ) =>
  ((T ×ˢ (T ×ˢ T)) ×ˢ (T ×ˢ (T ×ˢ T))).filter
    (fun z => z.1.1 + z.1.2.1 + z.1.2.2 = z.2.1 + z.2.2.1 + z.2.2.2 ∧
      z.2.1 + L < z.1.1 ∧ z.2.2.1 + L < z.1.2.1 ∧
      z.2.2.2 ≤ z.1.2.2 + Q)) T L Q
        simp only [mem_filter,mem_product]
        exact ⟨⟨⟨hxd,hye,hz⟩,hx,hy,hzde⟩,by omega,by omega,by omega,by omega⟩
      · rintro ⟨⟨d,e⟩,x,y,z⟩ _ ⟨⟨d',e'⟩,x',y',z'⟩ _ h
        simp only [code,Prod.mk.injEq] at h
        obtain ⟨⟨hd,he',hz⟩,hx,hy,_⟩ := h
        have hd' : d = d' := by omega
        have he'' : e = e' := by omega
        subst_vars
        rfl

/-- Failure of simultaneous suppression forces a quadratic supply of three
popular, macroscopically separated differences at a single spacing. Each pair
contributes a cube of distinct equal-three-sum sextuples of very short triple starts. -/
theorem failure_obstruction (A : Finset ℕ) {Q L : ℕ} {B : ℝ}
    (hscale : (66*(1+2*66)*2)*L ≤ Q)
    (hfail : ¬ ∃ d : ℕ, 0 < d ∧ d ≤ Q ∧ ∀ s : ℕ, 0 < s → s ≤ 4 →
      1 + ((A.filter (fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧ x+d+s∈A ∧ x+d+2*s∈A)).card : ℝ) ≤ B) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 4 ∧
      let good (d : ℕ) := ⌊B⌋₊ ≤ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A s) d).card
      let E := (fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) (fun _ d => good d) 0 L Q
      L^2 ≤ (66^3*4)*E.card ∧
      E.card*⌊B⌋₊^3 ≤ ((fun (T : Finset ℕ) (L Q : ℕ) =>
  ((T ×ˢ (T ×ˢ T)) ×ˢ (T ×ˢ (T ×ˢ T))).filter
    (fun z => z.1.1 + z.1.2.1 + z.1.2.2 = z.2.1 + z.2.2.1 + z.2.2.2 ∧
      z.2.1 + L < z.1.1 ∧ z.2.2.1 + L < z.1.2.1 ∧
      z.2.2.2 ≤ z.1.2.2 + Q)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A s) L Q).card := by
  classical
  let P (t d : ℕ) := ⌊B⌋₊ ≤ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A (t+1)) d).card
  have cover (d : ℕ) (hd : 0 < d) (hdQ : d ≤ Q) : ∃ t < 4, P t d := by
    by_contra! h
    apply hfail
    refine ⟨d,hd,hdQ,?_⟩
    intro s hs hfour
    have ht := h (s-1) (by omega)
    change ¬ ⌊B⌋₊ ≤ ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A (s-1+1)) d).card at ht
    rw [show s-1+1=s by omega] at ht
    have hnat : ((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A s) d).card+1 ≤ ⌊B⌋₊ := by omega
    have hfloor : 0 < ⌊B⌋₊ := by omega
    have hB : 0 ≤ B := by
      by_contra! hnegative
      have := Nat.floor_of_nonpos hnegative.le
      omega
    rw [← overlaps_starts]
    have hcast : (((fun (T : Finset ℕ) (d : ℕ) => T.filter (fun x => x+d∈T)) ((fun (A : Finset ℕ) (s : ℕ) => A.filter (fun x => x+s∈A ∧ x+2*s∈A)) A s) d).card : ℝ)+1 ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast hnat
    linarith [Nat.floor_le hB]
  obtain ⟨t,ht,hpop⟩ := popular_schur hscale cover
  refine ⟨t+1,by omega,by omega,?_⟩
  change L^2 ≤ (66^3*4)*((fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) (fun _ d => P t d) 0 L Q).card ∧ _
  have heq : (fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) (fun _ d => P t d) 0 L Q = (fun (P : ℕ → ℕ → Prop) (s L Q : ℕ) =>
  ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
    (fun z => z.1+z.2 ≤ Q ∧ P s z.1 ∧ P s z.2 ∧ P s (z.1+z.2))) P t L Q := rfl
  rw [heq]
  refine ⟨hpop,energy_of_pairs _ ?_⟩
  intro p hp
  simp only [mem_filter,mem_product,mem_Icc] at hp
  exact ⟨hp.1.1.1,hp.1.2.1,hp.2⟩

/-- A single spacing has many short triple starts at the square-root density, and
its macroscopic Schur systems have large restricted three-sum energy. -/
def H1 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2^m*Erdos142.r 3 n = n → (∀ j, 0 < j → j < n → j < 2^m*Erdos142.r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 → n^2 ≤ 4*A.card^3 →
    let Q := n/1000000
    let L := Q/17556
    17556 ≤ Q →
    4*(Q:ℝ)*(n*((1:ℝ)/2^m)^(1+δ)) <
      ((Q+∑ i ∈ Icc 1 4, ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2 : ℕ):ℝ) →
    ∀ B : ℝ, D*n*((1:ℝ)/2^m)^(1+δ) ≤ B → ∀ s : ℕ, 0<s → s≤4 →
    let T := A.filter fun x => x+s∈A ∧ x+2*s∈A
    let U := fun d : ℕ => (T.filter fun x => x+d∈T).card
    let K := ⌊B⌋₊
    let E := ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
      fun z => z.1+z.2≤Q ∧ K≤U z.1 ∧ K≤U z.2 ∧ K≤U (z.1+z.2)
    let Z := ((T×ˢ(T×ˢT))×ˢ(T×ˢ(T×ˢT))).filter fun z =>
      z.1.1+z.1.2.1+z.1.2.2=z.2.1+z.2.2.1+z.2.2.2 ∧
      z.2.1+L<z.1.1 ∧ z.2.2.1+L<z.1.2.1 ∧ z.2.2.2≤z.1.2.2+Q
    L^2 ≤ (66^3*4)*E.card → E.card*K^3 ≤ Z.card →
    n*K ≤ 2*T.card^2 →
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ∀ t : ℕ, 0<t → t≤4 →
      1+((A.filter fun x => x+t∈A ∧ x+2*t∈A ∧ x+d∈A ∧ x+d+t∈A ∧ x+d+2*t∈A).card:ℝ) ≤ B

/-- At a sparser spacing, every one of the three translations in each popular
Schur pair has pair correlation exceeding twice the interval density prediction. -/
def H2 : Prop :=
  ∃ δ D : ℝ, 0 < δ ∧ 1 ≤ D ∧ ∀ m n : ℕ, 2000000 ≤ n →
    2^m*Erdos142.r 3 n = n → (∀ j, 0 < j → j < n → j < 2^m*Erdos142.r 3 j) →
    ∀ A : Finset ℕ, A ⊆ Icc 1 n → (A : Set ℕ).IsAPOfLengthFree 4 → n^2 ≤ 4*A.card^3 →
    let Q := n/1000000
    let L := Q/17556
    17556 ≤ Q →
    4*(Q:ℝ)*(n*((1:ℝ)/2^m)^(1+δ)) <
      ((Q+∑ i ∈ Icc 1 4, ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2 : ℕ):ℝ) →
    ∀ B : ℝ, D*n*((1:ℝ)/2^m)^(1+δ) ≤ B → ∀ s : ℕ, 0<s → s≤4 →
    let T := A.filter fun x => x+s∈A ∧ x+2*s∈A
    let U := fun d : ℕ => (T.filter fun x => x+d∈T).card
    let K := ⌊B⌋₊
    let E := ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
      fun z => z.1+z.2≤Q ∧ K≤U z.1 ∧ K≤U z.2 ∧ K≤U (z.1+z.2)
    let Z := ((T×ˢ(T×ˢT))×ˢ(T×ˢ(T×ˢT))).filter fun z =>
      z.1.1+z.1.2.1+z.1.2.2=z.2.1+z.2.2.1+z.2.2.2 ∧
      z.2.1+L<z.1.1 ∧ z.2.2.1+L<z.1.2.1 ∧ z.2.2.2≤z.1.2.2+Q
    L^2 ≤ (66^3*4)*E.card → E.card*K^3 ≤ Z.card →
    2*T.card^2 < n*K → (∀ z∈E, 2*T.card^2 < n*U z.1 ∧ 2*T.card^2 < n*U z.2 ∧
      2*T.card^2 < n*U (z.1+z.2)) →
    ∃ d : ℕ, 0<d ∧ d≤Q ∧ ∀ t : ℕ, 0<t → t≤4 →
      1+((A.filter fun x => x+t∈A ∧ x+2*t∈A ∧ x+d∈A ∧ x+d+t∈A ∧ x+d+2*t∈A).card:ℝ) ≤ B

/-- A bounded scale is absorbed by the uniform constant at any positive dyadic
crossing. This removes every case with a zero macroscopic window. -/
theorem finite_crossing {m n M : ℕ} {δ D : ℝ} (hn : 0<n) (hnM : n≤M)
    (hcross : 2^m*Erdos142.r 3 n = n) (hd : δ≤1) (hD : 2*(M:ℝ)^2≤D)
    (A : Finset ℕ) (hA : A⊆Icc 1 n) :
    ∀ s d : ℕ, 1+((A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
      x+d+s∈A ∧ x+d+2*s∈A).card:ℝ) ≤ D*n*((1:ℝ)/2^m)^(1+δ) := by
  intro s d
  let y := (1:ℝ)/2^m
  have hy : 0<y := by dsimp [y]; positivity
  have hy1 : y≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hm : (2:ℝ)^m ≤ M := by
    exact_mod_cast (OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.two_pow_le_of_crossing hn hcross).trans hnM
  have hMy : 1 ≤ (M:ℝ)*y := by
    dsimp only [y]
    rw [← div_eq_mul_one_div,le_div_iff₀ (by positivity : (0:ℝ)<2^m)]
    simpa using hm
  have hysq : y^2 ≤ y^(1+δ) := by
    calc y^2 = y^(2:ℝ) := by norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hscale : 1 ≤ (M:ℝ)^2*y^(1+δ) := calc
    1 ≤ ((M:ℝ)*y)^2 := one_le_pow₀ hMy
    _ = _ := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hysq (sq_nonneg _)
  have hcount : ((A.filter fun x => x+s∈A ∧ x+2*s∈A ∧ x+d∈A ∧
      x+d+s∈A ∧ x+d+2*s∈A).card:ℝ) ≤ n := by
    exact_mod_cast (card_filter_le _ _).trans (show A.card≤n by simpa using card_le_card hA)
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  calc _ ≤ 2*(n:ℝ) := by linarith
    _ ≤ 2*n*((M:ℝ)^2*y^(1+δ)) := le_mul_of_one_le_right (by positivity) hscale
    _ = (2*(M:ℝ)^2)*n*y^(1+δ) := by ring
    _ ≤ D*n*y^(1+δ) := by gcongr

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.H1 := by
  classical
  rintro ⟨δ₁,D₁,hδ₁,hD₁,hfirst⟩ ⟨δ₂,D₂,hδ₂,hD₂,hsecond⟩
  let δ := min 1 (min δ₁ δ₂)
  let M : ℕ := 17556*1000000
  let D := max (2*(M:ℝ)^2) (max D₁ D₂)
  have hδ : 0<δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
  have hdl : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hDl : D₁≤D := (le_max_left _ _).trans (le_max_right _ _)
  have hDr : D₂≤D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨δ,D,hδ,hD₁.trans hDl,?_⟩
  intro m n hn hc hprefix A hA hfree hdense hrich
  let Q := n/1000000
  let L := Q/17556
  let y := (1:ℝ)/2^m
  let B := D*n*y^(1+δ)
  have hQ : 0 < Q := by dsimp [Q]; omega
  by_cases hlarge : 17556 ≤ Q
  · by_contra fail
    have hscale : (66*(1+2*66)*2)*L ≤ Q := by
      dsimp only [L]
      norm_num
      omega
    obtain ⟨s,hs,hfour,hcount,henergy⟩ := failure_obstruction A (L:=L) (B:=B) hscale fail
    let T := A.filter fun x => x+s∈A ∧ x+2*s∈A
    let U (d : ℕ) := (T.filter fun x => x+d∈T).card
    let K := ⌊B⌋₊
    let E := ((Icc (L+1) Q) ×ˢ (Icc (L+1) Q)).filter
      fun z => z.1+z.2≤Q ∧ K≤U z.1 ∧ K≤U z.2 ∧ K≤U (z.1+z.2)
    have hcount' : L^2 ≤ (66^3*4)*E.card := by
      refine hcount.trans_eq (congrArg (fun F : Finset (ℕ × ℕ) => (66^3*4)*F.card) ?_)
      ext z
      simp only [E,T,U,K,mem_filter]
    have henergy' : E.card*K^3 ≤
        (((T×ˢ(T×ˢT))×ˢ(T×ˢ(T×ˢT))).filter fun z =>
          z.1.1+z.1.2.1+z.1.2.2=z.2.1+z.2.2.1+z.2.2.2 ∧
          z.2.1+L<z.1.1 ∧ z.2.2.1+L<z.1.2.1 ∧ z.2.2.2≤z.1.2.2+Q).card := by
      refine le_trans (le_of_eq (congrArg (fun F : Finset (ℕ × ℕ) => F.card*K^3) ?_)) henergy
      ext z
      simp only [E,T,U,K,mem_filter]
    have smaller {δ' D' : ℝ} (he : δ ≤ δ') (hc' : D' ≤ D) (hpos : 1 ≤ D') :
        D'*n*y^(1+δ') ≤ B ∧
          4*(Q:ℝ)*(n*y^(1+δ')) <
            ((Q+∑ i ∈ Icc 1 4, ((A.filter fun x => x+i∈A ∧ x+2*i∈A).card)^2:ℕ):ℝ) := by
      have hp := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1.dyadic_rpow_antitone (m:=m) he
      change y^(1+δ') ≤ y^(1+δ) at hp
      have hDpos : 0≤D' := by linarith
      have hy : 0 < y := by dsimp [y]; positivity
      constructor
      · change D'*n*y^(1+δ') ≤ D*n*y^(1+δ)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hc' (by positivity)) hp
          (Real.rpow_nonneg hy.le _) (by positivity)
      · apply lt_of_le_of_lt _ hrich
        gcongr
    by_cases hm : n*K ≤ 2*T.card^2
    · obtain ⟨hb,hrich'⟩ := smaller hdl hDl hD₁
      exact fail (hfirst m n hn hc hprefix A hA hfree hdense hlarge hrich' B hb s hs hfour
        hcount' henergy' hm)
    · obtain ⟨hb,hrich'⟩ := smaller hdr hDr hD₂
      have hexcess : 2*T.card^2 < n*K := by omega
      apply fail (hsecond m n hn hc hprefix A hA hfree hdense hlarge hrich' B hb s hs hfour
        hcount' henergy' hexcess ?_)
      intro z hz
      change z ∈ E at hz
      have hz := mem_filter.mp hz
      obtain ⟨_,_,h1,h2,h3⟩ := hz
      exact ⟨hexcess.trans_le (Nat.mul_le_mul_left n h1),
        hexcess.trans_le (Nat.mul_le_mul_left n h2),hexcess.trans_le (Nat.mul_le_mul_left n h3)⟩
  · have hnM : n ≤ M := by dsimp [Q] at hlarge; dsimp [M]; omega
    refine ⟨1,by decide,hQ,fun s _ _ => ?_⟩
    exact finite_crossing (by omega) hnM hc (min_le_left _ _) (le_max_left _ _) A hA s 1


end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R3_H1_R2_H2_R1_H1_R1
