import OMAStatements.S_oeis_a401735

/-!
# First threshold crossings in the greedy square coloring

Credit: @masmt555. Alper Ferudun proposed the diagonal dominance conjecture (OEIS A401735). His
A399521 gives a finite-state proof of row periodicity and notes the unbounded
maxima of periodic parts. The common-window bound, first-crossing conditions
and explicit kernel-checked infinite strip below implement a finite test per row.
The mex witnesses, their distinct-side bound, the diagonal witness and the
Gallai-Witt specialization are also in DevinWatson's PR 117273 for A401736.
That related reduction concerns unboundedness on the diagonal. Here the recurring
threshold condition by itself implies that conclusion, without the transient
threshold hypothesis.
-/

namespace GreedyStrip
open OMA.S_oeis_a401735

-- The elementary mex witness and side count follow DevinWatson, project PR 117273,
-- written there for the recursive function of A401736. Here T is any solution of IsT.
lemma witness {T : ℕ → ℕ → ℕ} (ht : IsT T) {x y c : ℕ} (hc : c < T x y) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ min x y ∧ T (x-d) y = c ∧ T x (y-d) = c ∧ T (x-d) (y-d) = c := by
  by_contra hh
  have hm : c ∈ {c : ℕ | ¬∃ d : ℕ, 1≤d ∧ d ≤ min x y ∧
      T (x-d) y=c ∧ T x (y-d)=c ∧ T (x-d) (y-d)=c} := hh
  have le := Nat.sInf_le hm
  rw [← ht x y] at le
  omega

lemma color_le {T : ℕ → ℕ → ℕ} (ht : IsT T) (x y : ℕ) : T x y ≤ y := by
  by_contra! hh
  have witnesses (c : Fin (T x y)) := witness ht c.isLt
  choose f hf using witnesses
  let side : Fin (T x y) → Fin y := fun c => ⟨f c - 1, by
    have h := hf c
    omega⟩
  have inj : Function.Injective side := by
    intro c b he
    have e := congrArg Fin.val he
    have ec := hf c
    have eb := hf b
    change f c-1=f b-1 at e
    have fd : f c=f b := by omega
    apply Fin.ext
    have p := ec.2.2.1
    rw [fd,eb.2.2.1] at p
    exact p.symm
  have m := Fintype.card_le_of_injective side inj
  exact (show ¬T x y≤y by omega) (by simpa using m)

lemma eq_column_from_windows {T : ℕ → ℕ → ℕ} (ht : IsT T) {y a b : ℕ}
    (ha : y≤a) (hb : y≤b) (h :
      ∀ d, 1≤d → d≤y → ∀ z≤y, T (a-d) z=T (b-d) z) :
    ∀ z≤y, T a z=T b z := by
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hz
    rw [ht a z,ht b z]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    apply not_congr
    constructor <;> rintro ⟨d,hd,hm,e,f,g⟩
    · have dz : d≤z := le_trans hm (min_le_right _ _)
      have H := h d hd (by omega) z hz
      have H' := h d hd (by omega) (z-d) (by omega)
      have H'' := ih (z-d) (by omega) (by omega)
      exact ⟨d,hd,le_min (by omega) dz,H ▸ e,H'' ▸ f,H' ▸ g⟩
    · have dz : d≤z := le_trans hm (min_le_right _ _)
      have H := h d hd (by omega) z hz
      have H' := h d hd (by omega) (z-d) (by omega)
      have H'' := ih (z-d) (by omega) (by omega)
      exact ⟨d,hd,le_min (by omega) dz,H.symm ▸ e,H''.symm ▸ f,H'.symm ▸ g⟩

/-- Equal sliding windows determine the entire future of a finite strip. -/
lemma equal_future {T : ℕ → ℕ → ℕ} (ht : IsT T) {y a b : ℕ}
    (start : ∀ t<y, ∀ z≤y, T (a+t) z = T (b+t) z) :
    ∀ t, ∀ z≤y, T (a+t) z=T (b+t) z := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases small : t<y
    · exact start t small
    · apply eq_column_from_windows ht (by omega) (by omega)
      intro d hd hd' z hz
      have eq := ih (t-d) (by omega) z hz
      convert eq using 2 <;> omega

/-- A single periodic phase simultaneously governs all lower rows. The finite-state
argument and a related sharper period bound occur in Ferudun's A399521. -/
theorem strip_cycle {T : ℕ → ℕ → ℕ} (ht : IsT T) (y : ℕ) :
    ∃ i j : ℕ, i<j ∧ j≤(y+1)^(y*(y+1)) ∧ ∀ t, ∀ z≤y,
      T (y+1+i+t) z=T (y+1+j+t) z := by
  let S := Fin y → Fin (y+1) → Fin (y+1)
  let N := (y+1)^(y*(y+1))
  have card : Fintype.card S=N := by
    simp [S,N,← pow_mul,Nat.mul_comm]
  let window (c : ℕ) : S := fun t z => ⟨T (y+1+c+t) z, by
    have := color_le ht (y+1+c+t) z
    omega⟩
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (N+1) => window i) (by simp [card])
  have equal {a b : ℕ} (he : window a=window b) : ∀ t, ∀ z≤y,
      T (y+1+a+t) z=T (y+1+b+t) z := by
    apply equal_future ht
    intro t ht' z hz
    exact congrArg Fin.val (congrFun (congrFun he ⟨t,ht'⟩) ⟨z,by omega⟩)
  have ordered : ∃ a b : ℕ, a<b ∧ b≤N ∧ ∀ t, ∀ z≤y,
      T (y+1+a+t) z=T (y+1+b+t) z := by
    rcases lt_or_gt_of_ne hne with hab|hba
    · exact ⟨a,b,hab,by omega,equal he⟩
    · exact ⟨b,a,hba,by omega,equal he.symm⟩
  exact ordered

/-- Every column beyond its row index has a representative at or before the finite
window bound, no later than the original, agreeing on the whole lower strip. -/
theorem finite_representative {T : ℕ → ℕ → ℕ} (ht : IsT T) (y x : ℕ) (hy : y<x) :
    ∃ j, y<j ∧ j≤x ∧ j≤y+1+(y+1)^(y*(y+1)) ∧ ∀ z≤y, T j z=T x z := by
  let N := (y+1)^(y*(y+1))
  obtain ⟨i,j,hij,hj,same⟩ := strip_cycle ht y
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x≤y+1+N
    · exact ⟨x,hy,le_rfl,hx,by simp⟩
    · let t := x-(y+1+j)
      have xeq : x=y+1+j+t := by dsimp [t]; omega
      have small : y+1+i+t<x := by omega
      obtain ⟨k,yk,kx,kb,hh⟩ := ih _ small (by omega)
      exact ⟨k,yk,by omega,kb,fun z hz => (hh z hz).trans (xeq ▸ same t z hz)⟩

theorem row_dominance_finite_iff {T : ℕ → ℕ → ℕ} (ht : IsT T) (y : ℕ) :
    (∀ x, y<x → T x y≤(Finset.range x).sup (fun k => T k k)) ↔
    ∀ x, y<x → x≤y+1+(y+1)^(y*(y+1)) →
      T x y≤(Finset.range x).sup (fun k => T k k) := by
  refine ⟨fun h x hy _ => h x hy, ?_⟩
  intro h x hy
  obtain ⟨j,hj,hx,hb,row⟩ := finite_representative ht y x hy
  rw [← row y le_rfl]
  exact (h j hj hb).trans (Finset.sup_mono (Finset.range_mono hx))
end GreedyStrip

namespace GreedyStrip
open OMA.S_oeis_a401735

lemma avoids_square {T : ℕ → ℕ → ℕ} (ht : IsT T) {x y d : ℕ} (hd : 1≤d) (hm : d ≤ min x y) :
    ¬(T (x-d) y=T x y ∧ T x (y-d)=T x y ∧ T (x-d) (y-d)=T x y) := by
  let P := {c : ℕ | ¬∃ i : ℕ, 1 ≤ i ∧ i ≤ min x y ∧
    T (x-i) y=c ∧ T x (y-i)=c ∧ T (x-i) (y-i)=c}
  have ne : P.Nonempty := by
    refine ⟨(Finset.range (x+1)).sup (fun i => T (x-i) y)+1,?_⟩
    rintro ⟨i,hi,hm,e,_,_⟩
    have eq := Finset.le_sup (f:=fun i => T (x-i) y)
      (Finset.mem_range.mpr (show i<x+1 by omega))
    omega
  have ok := Nat.sInf_mem ne
  change sInf P ∈ P at ok
  have v : T x y = sInf P := ht x y
  rw [← v] at ok
  exact fun bad => ok ⟨d,hd,hm,bad⟩

end GreedyStrip

namespace GreedyStrip
open OMA.S_oeis_a401735

/-- A second fixed finite strip fragment detects exactly the colors that recur
arbitrarily late. The location is uniform over all arrays satisfying the mex rule. -/
theorem window_detects_recurrence {T : ℕ → ℕ → ℕ} (ht : IsT T) (y c : ℕ) :
    let B := y+1+(y+1)^(y*(y+1))
    (∀ N, ∃ x≥N, T x y=c) ↔ ∃ r<B, T (B+r) y=c := by
  dsimp only
  let B := y+1+(y+1)^(y*(y+1))
  obtain ⟨i,j,ij,jb,cycle⟩ := strip_cycle ht y
  let p := j-i
  have hp : 0<p := Nat.sub_pos_of_lt ij
  have pB : p<B := by dsimp [p,B]; omega
  have shift (t : ℕ) : T (B+t+p) y=T (B+t) y := by
    have h := cycle (B+t-(y+1+i)) y le_rfl
    have eq₁ : y+1+i+(B+t-(y+1+i))=B+t := by dsimp [B]; omega
    have eq₂ : y+1+j+(B+t-(y+1+i))=B+t+p := by dsimp [B,p]; omega
    rwa [eq₁,eq₂,eq_comm] at h
  have mult (r q : ℕ) : T (B+(r+q*p)) y=T (B+r) y := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show B+(r+(q+1)*p)=B+(r+q*p)+p by ring,shift,ih]
  constructor
  · intro recurs
    obtain ⟨x,hx,e⟩ := recurs B
    let t := x-B
    have eq : x=B+t := by dsimp [t]; omega
    let r := t%p
    have decomp : r+(t/p)*p=t := by simpa [r,Nat.mul_comm] using Nat.mod_add_div t p
    refine ⟨r,(Nat.mod_lt _ hp).trans pB,?_⟩
    have H := mult r (t/p)
    rwa [decomp,← eq,e,eq_comm] at H
  · rintro ⟨r,_,e⟩ N
    refine ⟨B+(r+N*p),?_,(mult r N).trans e⟩
    have h := Nat.mul_le_mul_left N hp
    omega
end GreedyStrip

namespace GreedyStrip
open OMA.S_oeis_a401735
open Filter

/-- Bounded steps to same-row witnesses make recurring colors an initial interval. -/
theorem recurrent_down {T : ℕ → ℕ → ℕ} (ht : IsT T) {y c b : ℕ} (hb : b<c)
    (many : ∀ N, ∃ x≥N, T x y=c) : ∀ N, ∃ x≥N, T x y=b := by
  intro N
  obtain ⟨x,hx,eq⟩ := many (N+y)
  obtain ⟨d,_,hd,e,_,_⟩ := witness ht (lt_of_lt_of_eq hb eq.symm)
  exact ⟨x-d,by have := hd.trans (min_le_right _ _); omega,e⟩

/-- The unboundedness of maximum colors of periodic tails is noted by Ferudun (A399521).
This proof shifts the full array by one common nonprincipal ultrafilter. -/
theorem unbounded_recurrent {T : ℕ → ℕ → ℕ} (ht : IsT T) (cap : ℕ) :
    ∃ y c : ℕ, cap<c ∧ ∀ N, ∃ x≥N, T x y=c := by
  classical
  let F := Ultrafilter.of (Filter.atTop : Filter ℕ)
  have pick (p : ℕ×ℕ) : ∃ c : ℕ, ∀ᶠ n in F, T (n+p.1) p.2=c := by
    have all : ∀ᶠ n in F, ∃ c∈(Finset.range (p.2+1):Set ℕ), T (n+p.1) p.2=c := by
      exact Eventually.of_forall (fun n => ⟨_,Finset.mem_range.mpr (by have := color_le ht (n+p.1) p.2; omega),rfl⟩)
    obtain ⟨c,_,hc⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).mp all
    exact ⟨c,hc⟩
  choose C hC using pick
  have frequent (p : ℕ×ℕ) (N : ℕ) : ∃ x≥N, T x p.2=C p := by
    have large : ∀ᶠ n in F, N≤n := (eventually_ge_atTop N).filter_mono (Ultrafilter.of_le _)
    obtain ⟨n,hn,hv⟩ := (large.and (hC p)).exists
    exact ⟨n+p.1,by omega,hv⟩
  by_contra! hh
  have bounded (p : ℕ×ℕ) : C p≤cap := by
    by_contra! bad
    obtain ⟨m,hm⟩ := hh p.2 (C p) bad
    obtain ⟨x,hx,e⟩ := frequent p m
    exact hm x hx e
  let coloring : ℕ×ℕ → Fin (cap+1) := fun p => ⟨C p,by have := bounded p; omega⟩
  -- The square specialization of Gallai-Witt also appears in DevinWatson, PR 117273.
  obtain ⟨a,ha,b,c,hc⟩ := Combinatorics.exists_mono_homothetic_copy
    ({(0,0),(1,0),(0,1),(1,1)} : Finset (ℕ×ℕ)) coloring
  rcases b with ⟨b₁,b₂⟩
  have e₀ := congrArg Fin.val (hc (0,0) (by simp))
  have e₁ := congrArg Fin.val (hc (1,0) (by simp))
  have e₂ := congrArg Fin.val (hc (0,1) (by simp))
  have e₃ := congrArg Fin.val (hc (1,1) (by simp))
  simp only [coloring,Prod.smul_mk,smul_eq_mul,mul_zero,mul_one,
    zero_add,Prod.mk_add_mk] at e₀ e₁ e₂ e₃
  have common := (((hC (b₁,b₂)).and (hC (a+b₁,b₂))).and (hC (b₁,a+b₂))).and (hC (a+b₁,a+b₂))
  obtain ⟨n,⟨⟨v₀,v₁⟩,v₂⟩,v₃⟩ := common.exists
  have r₀ := v₀.trans e₀
  have r₁ := v₁.trans e₁
  have r₂ := v₂.trans e₂
  have r₃ := v₃.trans e₃
  dsimp only at r₀ r₁ r₂ r₃
  apply avoids_square (T:=T) ht (x:=n+(a+b₁)) (y:=a+b₂) (d:=a) ha (le_min (by omega) (by omega))
  rw [show n+(a+b₁)-a=n+b₁ by omega,show a+b₂-a=b₂ by omega]
  exact ⟨r₂.trans r₃.symm,r₁.trans r₃.symm,r₀.trans r₃.symm⟩

/-- Every color recurs in at least one row. -/
theorem all_recurrent {T : ℕ → ℕ → ℕ} (ht : IsT T) (c : ℕ) :
    ∃ y, ∀ N, ∃ x≥N, T x y=c := by
  obtain ⟨y,k,hk,h⟩ := unbounded_recurrent ht c
  exact ⟨y,recurrent_down ht hk h⟩
end GreedyStrip

namespace GreedyStrip
open OMA.S_oeis_a401735

/-- The noncomputable mex characterization determines a table from the two ordinary
greedy certificates: every smaller color is forbidden and the chosen color is allowed. -/
theorem agrees_with_table {T : ℕ → ℕ → ℕ} (ht : IsT T) (A : ℕ → ℕ → ℕ) (M N : ℕ)
    (check : ∀ x<M, ∀ y<N,
      (∀ c<A x y, ∃ d, 0<d ∧ d ≤ min x y ∧ A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c) ∧
      (∀ d, 0<d → d ≤ min x y →
        ¬(A (x-d) y=A x y ∧ A x (y-d)=A x y ∧ A (x-d) (y-d)=A x y))) :
    ∀ x<M, ∀ y<N, T x y=A x y := by
  intro x hx y hy
  induction n : x+y using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    obtain ⟨low,ok⟩ := check x hx y hy
    have prev (d : ℕ) (hd : 0<d) (hm : d ≤ min x y) :
        T (x-d) y=A (x-d) y ∧ T x (y-d)=A x (y-d) ∧ T (x-d) (y-d)=A (x-d) (y-d) := by
      have := hm.trans (min_le_left _ _)
      have := hm.trans (min_le_right _ _)
      exact ⟨ih _ (by omega) _ (by omega) _ hy rfl,ih _ (by omega) _ hx _ (by omega) rfl,
        ih _ (by omega) _ (by omega) _ (by omega) rfl⟩
    apply le_antisymm
    · rw [ht x y]
      apply Nat.sInf_le
      rintro ⟨d,hd,hm,a,b,c⟩
      obtain ⟨p,q,r⟩ := prev d hd hm
      exact ok d hd hm ⟨p ▸ a,q ▸ b,r ▸ c⟩
    · by_contra! H
      obtain ⟨d,hd,hm,p,q,r⟩ := low _ H
      have legal : T x y ∈ {c : ℕ | ¬∃ j : ℕ, 1 ≤ j ∧ j ≤ min x y ∧
          T (x-j) y=c ∧ T x (y-j)=c ∧ T (x-j) (y-j)=c} := by
        rw [ht x y]
        apply Nat.sInf_mem
        refine ⟨(Finset.range (x+1)).sup (fun j => T (x-j) y)+1,?_⟩
        rintro ⟨j,hj,hm,e,_,_⟩
        have le := Finset.le_sup (f:=fun j => T (x-j) y)
          (Finset.mem_range.mpr (show j<x+1 by omega))
        omega
      obtain ⟨p₁,p₂,p₃⟩ := prev d hd hm
      exact legal ⟨d,hd,hm,p₁.trans p,p₂.trans q,p₃.trans r⟩

private lemma mask_bit (L : List ℕ) (s i : ℕ) :
    (L.foldl (· ||| ·) s).testBit i=true ↔ s.testBit i=true ∨ ∃ v∈L, v.testBit i=true := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons,ih]
    simp [Nat.testBit_or,or_assoc]

lemma mask_iff (A : ℕ → ℕ → ℕ) (x y c : ℕ) :
    (((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := A (x-d) y
    if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0).testBit c=true ↔ ∃ d, 0<d ∧ d ≤ min x y ∧
      A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c := by
  rw [mask_bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨v,⟨i,hi,rfl⟩,hb⟩
    split at hb
    · rename_i ok
      rw [Nat.testBit_two_pow] at hb
      have hv := of_decide_eq_true hb
      exact ⟨i+1,by omega,by omega,hv,ok.1.trans hv,ok.2.trans hv⟩
    · simp at hb
  · rintro ⟨d,hd,hm,e,f,g⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    refine ⟨2^c,⟨i,by omega,?_⟩,Nat.testBit_two_pow_self⟩
    simp [e,f,g]

lemma mask_cert (A : ℕ → ℕ → ℕ) (x y : ℕ) (H : let m := ((List.range (min x y)).map (fun i =>
    let d := i+1
    let c := A (x-d) y
    if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0
      (!m.testBit (A x y) && (List.range (A x y)).all (fun i => m.testBit i))=true) :
      (∀ c<A x y, ∃ d, 0<d ∧ d ≤ min x y ∧ A (x-d) y=c ∧ A x (y-d)=c ∧ A (x-d) (y-d)=c) ∧
      (∀ d, 0<d → d ≤ min x y →
        ¬(A (x-d) y=A x y ∧ A x (y-d)=A x y ∧ A (x-d) (y-d)=A x y)) := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,List.mem_range] at H
  exact ⟨fun c hc => (mask_iff A x y c).mp (H.2 c hc),
    fun d hd hm bad => by
      have hit := (mask_iff A x y _).mpr ⟨d,hd,hm,bad⟩
      simp_all⟩

/- The packed rows store three-bit cell values generated directly from the mex rule.
Every one of the 48 by 368 cells is checked, as are the two equal windows and
the earlier diagonal witness for every off-diagonal cell in this rectangle. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem strip_certificate :
    ∃ G : ℕ → ℕ → ℕ,
      (∀ T : ℕ → ℕ → ℕ, IsT T → ∀ x<368, ∀ y<48, T x y=G x y) ∧
      (∀ x<368, ∀ y<48, y<x → ∃ d<x, d<48 ∧ G d d=G x y) ∧
      (∀ i<47, ∀ j<48, G (256+i) j=G (320+i) j) ∧ G 47 47=7 := by
  let encoded : Array ℕ := #[
  0x0,
  0x208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208,
  0x240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240240,
  0x448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448448,
  0x289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000289000,
  0x491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208491208,
  0x4d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d22404d2240,
  0x691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448691448,
  0x28a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a28900000028a289000000,
  0x69a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a49120820869a491208208,
  0x4d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d22402404d14d2240240,
  0x89b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b69144844889b691448448,
  0x6946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90006946522c90004dc652289000,
  0x6e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e36994912086e3699491208,
  0x71b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d224071b4d24d2240,
  0x8d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488d26916994488da899691448,
  0x28a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a28900000000000028a28a28a289000000000000,
  0x2082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db6924912082082082086a24db692491208208208208,
  0x2402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d22402402402405117194d14d2240240240240,
  0x44844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b69144844844844869b91369b691448448448448,
  0x2c90002c90006926516946522c90002c90006926516946522c90002c90006926516946522c90002c90006926516946522c90002c90006926516946522c90002c90006926516946522c90002c90006926516946522c90002c90006926516946522c90002c90004da8596946522890002c90006d24514dc6522c90002890004da8596dc652289000289000,
  0x6912084912084db6d37236916912084912084db6d37236916912084912084db6d37236916912084912084db6d37236916912084912084db6d37236916912084912084db6d37236916912084912084db6d37236916912084912084db6d372369169120849120851b6d37236916912084912084db6d372369169120849120851b6d3723691691208491208,
  0x4d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d224075a7199634d24d32404d2240,
  0x6914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6916914486914488e48e48db6996914486914488e46e491b6916914486914488e46e491b699691448691448,
  0x2ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004936e28596522ca2890000004938e28596522ca2890000005138e285965a28a289000000,
  0x49a49120820872b8ec9136d949a49120820872b8ec9136d949a49120820872b8ec9136d949a49120820872b8ec9136d949a49120820872b8ec9136d949a49120820872b8ec9136d949a49120820872b8ec9136d949a49120820872b8ec9136d949a491208208ae3ae47138d949a4912082087238ec8d36d949a4912082086e38ec8d34d949a491208208,
  0x4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b1c72171a4d14d2240240724b2c72171a4d14d224024076491c72171a4d14d2240240b2491b71991a4d14d2240240,
  0x69b69144844892cb238dc8d169b69144844892cb238dc8d169b69144844892cb238dc8d169b69144844892cb238dc8d169b69144844892cb238dc8d169b69144844892cb238dc8d169b69144844892cb238dc8d169b69144844892cb238dc8d169c6914484488ecb238dc8d169b69144844892cb238dc8d169b69144844892db246dc8d169b691448448,
  0x6946522c90009659637126526946522c90009659637126526946522c90009659637126526946522c90009659637126526946522c90009659637126526946522c90009659637126526946522c90009659637126526946522c90009659637126526948522c900092571b71a6526948522c900055b96371a4524dc8522c90004e6b1b89a6524dc652289000,
  0x4e2699691208535b2a8e34a14e2699691208535b2a8e34a14e2699691208535b2a8e34a14e2699691208535b2a8e34a14e2699691208535b2a8e34a14e2699691208535b2a8e34a14e2699691208535b2a8e34a14e2699691208535b2a8e34a14e269969120852d9128e34a16e269969120852d9224e34a14e2699691208b74b228db6a14e2699491208,
  0x71a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa91c75b51271a4d24d3240baa95c95b51271c4d24d3240baa75c95a71271a4d24d3240bab91c76351271a4d24d2240,
  0x8db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b126d2ae28998db8a1699448b6a95a8d26998db899691448,
  0x28a28a28a28900000000000000000000000028b28b28b28a28a28a28a28900000000000000000000000028b28b28b28a28a28a28a28900000000000000000000000028b28b28b28a28a28a28a28900000000000000000000000028b28b28b28a28a28a28a28900000000000000000000000028c28b28b28a28a28a28a289000000000000000000000000,
  0x6a24db4924912082082082082082082082086a251c6924eb6a24db4924912082082082082082082082086a251c6924eb6a24db4924912082082082082082082082086a251c6924eb6a24db4924912082082082082082082082086a251c6924eb6a24db4924912082082082082082082082086a251c6924eb6a24db492491208208208208208208208208,
  0x51171a4d14d22402402402402402402402405117214da75951171a4d14d22402402402402402402402405117214da75951171a4d14d22402402402402402402402405117214da75951171a4d14d22402402402402402402402405117214da75951171a4d14d22402402402402402402402405517214da75951171a4d14d2240240240240240240240240,
  0x69b71349b6914484484484484484486484486a36d36a472369b71349b6914484484484484484486484486a36d36a472369b71349b6914484484484484484486484486a36d36a472369b71349b6914484484484484484486484486a36d36a472369b71349b6914484484484484484486484486a3ad36a392369b71369b691448448448448448448448448,
  0x6946516946522c90002c90002c90002c900069a65a4a29196946516946522c90002c90002c90002c900069a65a4a29196946516946522c90002c90002c90002c900069a65a4a29196946516946522c90002c90002c90002c900069a65a4a29196946516946522c90002c90002c90002c90004da45b52289151a85971c6522c9000289000289000289000,
  0x5237137236916912084912086912084912084db91372b6d35237137236916912084912086912084912084db91372b6d35237137236916912084912086912084912084db91372b6d35237137236916912084912086912084912084db91372b6d352371372369169120849120869120849120851b91372b6d35236d3723691691208491208691208491208,
  0x95a7197634d24d42404d22404d32404d2240b5ab1992c8d995a7197634d24d42404d22404d32404d2240b5ab1992c8d995a7197634d24d42404d22404d32404d2240b5ab1992c8d995a7197634d24d42404d22404d32404d224095a95992d8e175a7197634d24d42404d22404d32404d2240b5a71992c8d975a7217644d24d32404d22404d32404d2240,
  0x9238e48db6916994486914486914486914489536e4b1bb1a9238e48db6916994486914486914486914489536e4b1bb1a9238e48db6916994486914486914486914489536e4b1bb1a9238e48db6916994486914486914486914488d46e3b5cada9238e48db6916994486914486914486914488d36e495bb1a9648e48db691699448691448691448691448,
  0x5636928596d22ca28900000028a2c90000004948e28636d15636928596d22ca28900000028a2c90000004948e28636d15636928596d22ca28900000028a2c90000004948e28636d15636928596d22ca28900000028a2c90000004948e285b6d15638928596d22ca2890000002ca2c90000005538e28636d15136e285969a28a28900000028a289000000,
  0x8ec8ec9138d949a49120820849a4912082088e58eb6d489b8ec8ec9138d949a49120820849a4912082088e58eb6d489b8ec8ec9138d949a49120820849a4912082088e58eb6d489b8ec8ec9138d949a49120820849a4912082088e596b6d489b8ec8ec91b8d949a49120820849a49120820896392c75389cae3aec9134d989a49120820849a491208208,
  0x924b5c72171a4d14d22402404d14d224024096495c69c561924b5c72171a4d14d22402404d14d224024096495c69c561924b5c72171a4d14d22402404d14d224024096495c69c561924b5c72171a4d14d22402404d14d2240240ba495c69c561924b5c72171a4d14d22402404d14d224024092495b69c529b2491b71991a4d14d22402404d14d2240240,
  0x51bae39646d149c6916484484956916484484e3b248eb89c51bae39646d149c6916484484956916484484e3b248eb89c51bae39646d149c6916484484956916484484e3b248eb89c51bae39646d149c6916484484956916484484e3b248eb89ab2bd639646d149c69164844849c691448448aecb238e38a48ecd2b8dc6d189c69144844869b691448448,
  0x8ad8e37126526936522c90007146522c9000b24b1d9239298ad8e37126526936522c90007146522c9000b24b1d9239298ad8e37126526936522c90007146522c9000b24b1d9239298ad8e37126526936522c900071c6522c9000924b2c7234e149592371a6526936522c900051c6522c900092db1cb5d51952d91b89a6526946522c90004dc652289000,
  0x5359224a34918dc8998912086da69971120871c9124dd6db5359224a34918dc8998912086da69971120871c9124dd6db5359224a34918dc8998912086da69971120871b9124dd6db5359224a34918e48998912086da6996d1208b6b91295d91b52c9624a34916e46998912084e26996d1208b75922b24523d75b228e36a16e36994912084e2699491208,
  0x6e28dc75a51375c49a51424091b492493240ba37649aa8e96e28dc75a51375c49a51424091b492493240ba37649aa8e96e58dc75a51375a49a51424091b49249324092b72d72c9216eab1c96271375c49b4d224091a492493240babb5a96d959ba591cb6471271a4d34d224071a4d24932409a275a92c961bac71cb6451271b4d34d324071a4d24d2240,
  0x7128929228996da8998996485239198996485548dc55351a7128929228996da8998996485239198996485548dc55351ab126929228996da8998996485239216996485144dc55351ab124929228998db8996996488db8e16996487124d4514b1ab128929128998db49989964891b721699448b1c8daad4adbf7296a8d26998d26916994488db899691448]
  let grid (x y : ℕ) : ℕ := (encoded[y]! >>> (3*x))%8
  let checkMask (A : ℕ → ℕ → ℕ) (x y : ℕ) : Bool :=
    let m := ((List.range (min x y)).map (fun i =>
        let d := i+1
        let c := A (x-d) y
        if A x (y-d)=c ∧ A (x-d) (y-d)=c then 2^c else 0)).foldl (· ||| ·) 0
    !m.testBit (A x y) && (List.range (A x y)).all (fun i => m.testBit i)
  have cert_0 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (0+j) y))=true := by decide +kernel
  have cert_16 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (16+j) y))=true := by decide +kernel
  have cert_32 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (32+j) y))=true := by decide +kernel
  have cert_48 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (48+j) y))=true := by decide +kernel
  have cert_64 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (64+j) y))=true := by decide +kernel
  have cert_80 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (80+j) y))=true := by decide +kernel
  have cert_96 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (96+j) y))=true := by decide +kernel
  have cert_112 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (112+j) y))=true := by decide +kernel
  have cert_128 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (128+j) y))=true := by decide +kernel
  have cert_144 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (144+j) y))=true := by decide +kernel
  have cert_160 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (160+j) y))=true := by decide +kernel
  have cert_176 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (176+j) y))=true := by decide +kernel
  have cert_192 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (192+j) y))=true := by decide +kernel
  have cert_208 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (208+j) y))=true := by decide +kernel
  have cert_224 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (224+j) y))=true := by decide +kernel
  have cert_240 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (240+j) y))=true := by decide +kernel
  have cert_256 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (256+j) y))=true := by decide +kernel
  have cert_272 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (272+j) y))=true := by decide +kernel
  have cert_288 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (288+j) y))=true := by decide +kernel
  have cert_304 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (304+j) y))=true := by decide +kernel
  have cert_320 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (320+j) y))=true := by decide +kernel
  have cert_336 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (336+j) y))=true := by decide +kernel
  have cert_352 : (List.range 16).all (fun j => (List.range 48).all (fun y => checkMask grid (352+j) y))=true := by decide +kernel
  have certified (x : ℕ) (hx : x<368) (y : ℕ) (hy : y<48) : checkMask grid x y=true := by
    by_cases h : x < 16
    · have e := ((List.all_eq_true.mp cert_0) (x-0) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 0+(x-0)=x by omega] using w
    by_cases h : x < 32
    · have e := ((List.all_eq_true.mp cert_16) (x-16) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 16+(x-16)=x by omega] using w
    by_cases h : x < 48
    · have e := ((List.all_eq_true.mp cert_32) (x-32) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 32+(x-32)=x by omega] using w
    by_cases h : x < 64
    · have e := ((List.all_eq_true.mp cert_48) (x-48) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 48+(x-48)=x by omega] using w
    by_cases h : x < 80
    · have e := ((List.all_eq_true.mp cert_64) (x-64) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 64+(x-64)=x by omega] using w
    by_cases h : x < 96
    · have e := ((List.all_eq_true.mp cert_80) (x-80) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 80+(x-80)=x by omega] using w
    by_cases h : x < 112
    · have e := ((List.all_eq_true.mp cert_96) (x-96) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 96+(x-96)=x by omega] using w
    by_cases h : x < 128
    · have e := ((List.all_eq_true.mp cert_112) (x-112) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 112+(x-112)=x by omega] using w
    by_cases h : x < 144
    · have e := ((List.all_eq_true.mp cert_128) (x-128) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 128+(x-128)=x by omega] using w
    by_cases h : x < 160
    · have e := ((List.all_eq_true.mp cert_144) (x-144) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 144+(x-144)=x by omega] using w
    by_cases h : x < 176
    · have e := ((List.all_eq_true.mp cert_160) (x-160) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 160+(x-160)=x by omega] using w
    by_cases h : x < 192
    · have e := ((List.all_eq_true.mp cert_176) (x-176) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 176+(x-176)=x by omega] using w
    by_cases h : x < 208
    · have e := ((List.all_eq_true.mp cert_192) (x-192) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 192+(x-192)=x by omega] using w
    by_cases h : x < 224
    · have e := ((List.all_eq_true.mp cert_208) (x-208) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 208+(x-208)=x by omega] using w
    by_cases h : x < 240
    · have e := ((List.all_eq_true.mp cert_224) (x-224) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 224+(x-224)=x by omega] using w
    by_cases h : x < 256
    · have e := ((List.all_eq_true.mp cert_240) (x-240) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 240+(x-240)=x by omega] using w
    by_cases h : x < 272
    · have e := ((List.all_eq_true.mp cert_256) (x-256) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 256+(x-256)=x by omega] using w
    by_cases h : x < 288
    · have e := ((List.all_eq_true.mp cert_272) (x-272) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 272+(x-272)=x by omega] using w
    by_cases h : x < 304
    · have e := ((List.all_eq_true.mp cert_288) (x-288) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 288+(x-288)=x by omega] using w
    by_cases h : x < 320
    · have e := ((List.all_eq_true.mp cert_304) (x-304) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 304+(x-304)=x by omega] using w
    by_cases h : x < 336
    · have e := ((List.all_eq_true.mp cert_320) (x-320) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 320+(x-320)=x by omega] using w
    by_cases h : x < 352
    · have e := ((List.all_eq_true.mp cert_336) (x-336) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 336+(x-336)=x by omega] using w
    by_cases h : x < 368
    · have e := ((List.all_eq_true.mp cert_352) (x-352) (List.mem_range.mpr (by omega)))
      have w := (List.all_eq_true.mp e) y (List.mem_range.mpr hy)
      simpa only [show 352+(x-352)=x by omega] using w
    omega
  let firstDiagonal (c : ℕ) : ℕ := #[0,1,3,6,12,22,28,47][c]?.getD 0
  have samples : (List.range 368).all (fun x =>
      (List.range 48).all (fun y =>
        decide (y<x → firstDiagonal (grid x y)<x ∧ firstDiagonal (grid x y)<48 ∧
          grid (firstDiagonal (grid x y)) (firstDiagonal (grid x y))=grid x y)))=true := by decide +kernel
  
  have windows : (List.range 47).all (fun i =>
      (List.range 48).all (fun j => decide (grid (256+i) j=grid (320+i) j)))=true := by decide +kernel
  refine ⟨grid,fun T ht => agrees_with_table ht grid 368 48
    (fun x hx y hy => mask_cert grid x y (certified x hx y hy)),?_,?_,by decide +kernel⟩
  · intro x hx y hy hxy
    have data := of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp samples) x
      (List.mem_range.mpr hx))) y (List.mem_range.mpr hy))
    exact ⟨_,data hxy⟩
  · intro x hx y hy
    exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp windows) x
      (List.mem_range.mpr hx))) y (List.mem_range.mpr hy))

theorem dominance_through_47 {T : ℕ → ℕ → ℕ} (ht : IsT T) :
    T 47 47=7 ∧ ∀ x y, y≤47 → y<x → T x y ≤ (Finset.range x).sup (fun j => T j j) := by
  obtain ⟨G,agree,sample,window,peak⟩ := strip_certificate
  refine ⟨(agree T ht _ (by decide) _ (by decide)).trans peak,?_⟩
  have period : ∀ i, ∀ j≤47, T (256+i) j=T (320+i) j := by
    apply equal_future ht
    intro i hi j hj
    rw [agree T ht _ (by omega) _ (by omega),agree T ht _ (by omega) _ (by omega)]
    exact window _ hi _ (by omega)
  intro x y hy hxy
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x<368
    · obtain ⟨d,hd,hd',hg⟩ := sample x hx y (by omega) hxy
      rw [agree T ht _ hx _ (by omega),← hg,← agree T ht _ (by omega) _ hd']
      exact Finset.le_sup (f:=fun j => T j j) (Finset.mem_range.mpr hd)
    · let i := x-320
      have eq : x=320+i := by dsimp [i]; omega
      have he := period i y hy
      rw [← eq] at he
      rw [← he]
      have hlt : 256+i<x := by omega
      exact (ih (256+i) hlt (by omega)).trans (Finset.sup_mono (Finset.range_mono hlt.le))

end GreedyStrip

namespace OMA.R_oeis_a401735_R1
open OMA.S_oeis_a401735 GreedyStrip

/-- First post-diagonal crossing of a color which eventually disappears from this row. -/
def H1 : Prop := ∀ (T : ℕ → ℕ → ℕ), IsT T → ∀ y c x : ℕ,
  let B := y+1+(y+1)^(y*(y+1))
  47<y → 7<c → y<x → x≤B → c≤T x y →
  (∀ j, y<j → j<x → T j y<c) → (∀ r<B, T (B+r) y≠c) →
  ∃ k<x, T k k=c

/-- First post-diagonal crossing of a color that occurs arbitrarily far out in this row. -/
def H2 : Prop := ∀ (T : ℕ → ℕ → ℕ), IsT T → ∀ y c x : ℕ,
  let B := y+1+(y+1)^(y*(y+1))
  47<y → 7<c → y<x → x≤B → c≤T x y →
  (∀ j, y<j → j<x → T j y<c) → (∃ r<B, T (B+r) y=c) →
  ∃ k<x, T k k=c

private lemma first_crossing {T : ℕ → ℕ → ℕ} (ht : IsT T) {x y c : ℕ} (hy : y<x)
    (hc : c≤T x y) : ∃ j, y<j ∧ j≤x ∧ j≤y+1+(y+1)^(y*(y+1)) ∧ c≤T j y ∧
      ∀ m, y < m → m<j → T m y<c := by
  classical
  have ex : ∃ j, y<j ∧ c≤T j y := ⟨x,hy,hc⟩
  let j := Nat.find ex
  obtain ⟨hj,hv⟩ := Nat.find_spec ex
  obtain ⟨z,yz,_,zb,eq⟩ := finite_representative ht y x hy
  have mz := Nat.find_min' ex (show y<z ∧ c≤T z y from ⟨yz,(eq y le_rfl).symm ▸ hc⟩)
  refine ⟨j,hj,Nat.find_min' ex ⟨hy,hc⟩,mz.trans zb,hv,?_⟩
  intro m ym mj
  by_contra! hh
  have := Nat.find_min' ex (show y < m ∧ c≤T m y from ⟨ym,hh⟩)
  omega

/-- A diagonal color at least c supplies the identical color c on the diagonal,
by the southwest corner of its greedy witness. This argument is also in PR 117273. -/
private lemma same_diagonal {T : ℕ → ℕ → ℕ} (ht : IsT T) {x y c : ℕ} (hx : y<x)
    (hc : c≤T y y) : ∃ k<x, T k k=c := by
  rcases hc.eq_or_lt with he|hl
  · exact ⟨y,hx,he.symm⟩
  · obtain ⟨d,_,_,_,_,e⟩ := witness ht hl
    exact ⟨y-d,by omega,e⟩

/-- Each hypothesis is a consequence of the target; requiring the identical
color on the earlier diagonal is equivalent to the original maximum bound. -/
theorem exact_conditions (full : type_of% @OMA.S_oeis_a401735.main) : H1 ∧ H2 := by
  have wanted (T : ℕ → ℕ → ℕ) (ht : IsT T) (y c x : ℕ) (hy : y<x) (hc : c≤T x y) :
      ∃ k<x, T k k=c := by
    have nonempty : (Finset.range x).Nonempty := ⟨0,Finset.mem_range.mpr (by omega)⟩
    obtain ⟨j,hj,eq⟩ := Finset.exists_mem_eq_sup (Finset.range x) nonempty (fun k => T k k)
    have hh := hc.trans (full T ht x y hy)
    rw [eq] at hh
    exact same_diagonal ht (Finset.mem_range.mp hj) hh
  exact ⟨fun T ht y c x _ _ hy _ hc _ _ => wanted T ht y c x hy hc,
    fun T ht y c x _ _ hy _ hc _ _ => wanted T ht y c x hy hc⟩

/-- The recurring-color branch alone implies unboundedness of the diagonal,
the conjecture in the companion sequence A401736. -/
theorem diagonal_unbounded_of_H2 (h : H2) (T : ℕ → ℕ → ℕ) (ht : IsT T) (c : ℕ) :
    ∃ k, c<T k k := by
  let target := max c 47 + 1
  obtain ⟨y,r⟩ := all_recurrent ht target
  obtain ⟨x,hx,hv⟩ := r (y+1)
  obtain ⟨j,yj,_,jb,hit,first⟩ := first_crossing ht (show y<x by omega) hv.ge
  have cy : target≤y := hv ▸ color_le ht x y
  obtain ⟨k,_,e⟩ := h T ht y target j (by dsimp [target] at cy; omega)
    (by dsimp [target]; omega) yj jb hit first ((window_detects_recurrence ht y target).mp r)
  exact ⟨k,by rw [e]; dsimp [target]; omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401735.main := by
  intro transient recurrent T ht x y hy
  by_cases small : y≤47
  · exact (dominance_through_47 ht).2 x y small hy
  have peak : T 47 47=7 := (dominance_through_47 ht).1
  by_cases low : T x y≤7
  · have h := Finset.le_sup (f:=fun k => T k k) (Finset.mem_range.mpr (show 47<x by omega))
    rw [peak] at h
    exact low.trans h
  obtain ⟨j,yj,jx,jn,hit,first⟩ := first_crossing ht hy (le_refl (T x y))
  have earlier : ∃ k<j, T k k=T x y := by
    let B := y+1+(y+1)^(y*(y+1))
    by_cases r : ∃ t<B, T (B+t) y=T x y
    · exact recurrent T ht y _ j (by omega) (by omega) yj jn hit first r
    · push Not at r
      exact transient T ht y _ j (by omega) (by omega) yj jn hit first r
  obtain ⟨k,kh,e⟩ := earlier
  rw [← e]
  exact Finset.le_sup (f:=fun k => T k k) (Finset.mem_range.mpr (by omega))
end OMA.R_oeis_a401735_R1
