import OMAStatements.S_mo_165473
import Mathlib
open OMA.S_mo_165473 Set Filter Topology
private def Q {n} (x y : E n) := ∑ j, (y j-x j)^2
private lemma qshift {n} (x y : E n) (i : Fin (n+1)) (h : ℝ) : Q x (shift y i h) = Q x y + (2*(y i-x i)*h+h^2) := by
  classical
  calc
    _ = ∑ j, ((y j-x j)^2 + if j=i then 2*(y i-x i)*h+h^2 else 0) := by
      apply Finset.sum_congr rfl; intro j _; by_cases eq : j=i <;> simp [shift,eq] <;> ring
    _ = _ := by simp [Finset.sum_add_distrib,Q]
private lemma qbound {n} (x y : E n) (i : Fin (n+1)) : (y i-x i)^2 ≤ Q x y := Finset.single_le_sum (f := fun j => (y j-x j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
theorem OMA.solution : type_of% @OMA.S_mo_165473.main := by
  refine ⟨fun _ => 0, ?_⟩
  intro n u f g M hM hb h2 hc hz hl hs hp x hx
  exfalso
  have hpos := (hb x hx).1
  let a := u x / (2*t x)
  have ha : 0 < a := by dsimp [a]; positivity
  have hax : a*t x = u x/2 := by dsimp [a]; field_simp
  let R := t x + (2*(M+1))/a
  have hMpos := lt_of_lt_of_le hpos (hb x hx).2
  have hR : t x < R := by dsimp [R]; linarith [show 0 < (2*(M+1))/a by positivity]
  have hMR : M < a*R/2 := by dsimp [R]; field_simp; nlinarith [mul_pos ha hx]
  let d : ℝ := n+1
  have hd : 0 < d := by dsimp [d]; positivity
  let e := a/(2*d*R)
  have hRp : 0 < R := hx.trans hR
  have he : 0 < e := by dsimp [e]; positivity
  have hed : e*d*R = a/2 := by dsimp [e]; field_simp
  let B := fun y : E n => a*t y + e*(Q x y - d*(t y)^2)
  have low (y : E n) (hy : 0 ≤ t y) (hyr : t y ≤ R) : a*t y/2 + e*Q x y ≤ B y := by
    dsimp [B]; nlinarith [mul_nonneg (mul_nonneg (mul_nonneg he.le hd.le) hy) (sub_nonneg.mpr hyr), congrArg (fun z : ℝ => z*t y) hed]
  let L := M/e+1
  have hL : 0 < L := by dsimp [L]; positivity
  let S := Icc (fun j => x j-L) (fun j => x j+L) ∩ {y : E n | 0 ≤ t y ∧ t y ≤ R}
  have ht : Continuous (@t n) := continuous_apply _
  have hSc : IsCompact S := isCompact_Icc.inter_right (IsClosed.inter (isClosed_le continuous_const ht) (isClosed_le ht continuous_const))
  have hxs : x ∈ S := ⟨⟨fun _ => by dsimp; linarith, fun _ => by dsimp; linarith⟩,hx.le,hR.le⟩
  have hBc : Continuous B := by dsimp [B,Q,t]; fun_prop
  obtain ⟨y, hy, hmax⟩ := hSc.exists_isMaxOn ⟨x,hxs⟩ ((hc.mono (fun z hz => hz.2.1)).sub hBc.continuousOn)
  have get (z) (hz : z ∈ S) : u z-B z ≤ u y-B y := hmax hz
  have hxx : Q x x = 0 := by simp [Q]
  have hby : 0 < u y-B y := by
    apply lt_of_lt_of_le _ (get x hxs); dsimp only [B]; rw [hxx,hax]; nlinarith only [hpos,mul_nonneg (mul_nonneg he.le hd.le) (sq_nonneg (t x))]
  have hy0 := hy.2.1
  have hyr := hy.2.2
  have hqn : 0 ≤ Q x y := le_trans (sq_nonneg _) (qbound x y (Fin.last n))
  have hyt : 0 < t y := by by_contra! hh; have h := hz y (le_antisymm hh hy0); nlinarith [low y hy0 hyr, mul_nonneg he.le hqn, mul_nonneg ha.le hy0]
  have huy := (hb y hyt).2
  have hyR : t y < R := by by_contra! hh; have h := le_antisymm hyr hh; nlinarith [low y hy0 hyr, mul_nonneg he.le hqn,congrArg (fun z : ℝ => a*z) h]
  have hin (j) : x j-L < y j ∧ y j < x j+L := by
    have hj := mul_le_mul_of_nonneg_left (qbound x y j) he.le
    have hL' : e*L=M+e := by dsimp [L]; field_simp <;> ring
    have hsq : (y j-x j)^2 < L-1 := by apply (mul_lt_mul_iff_right₀ he).mp; nlinarith [low y hy0 hyr,mul_nonneg ha.le hy0]
    constructor <;> nlinarith [sq_nonneg (y j-x j-1/2),sq_nonneg (y j-x j+1/2)]
  have hn : S ∈ 𝓝 y := by
    apply Filter.inter_mem
    · have hevr (j) : ∀ᶠ z : E n in 𝓝 y, z j ∈ Ioo (x j-L) (x j+L) := (continuous_apply j).continuousAt.preimage_mem_nhds (Ioo_mem_nhds (hin j).1 (hin j).2)
      filter_upwards [eventually_all.mpr hevr] with z hz
      exact ⟨fun j => (hz j).1.le,fun j => (hz j).2.le⟩
    · exact ht.continuousAt.preimage_mem_nhds (Filter.mem_of_superset (Ioo_mem_nhds hyt hyR) Ioo_subset_Icc_self)
  have sh (i : Fin (n+1)) : Tendsto (shift y i) (𝓝 0) (𝓝 y) := by
    have h : Continuous (shift y i) := by apply continuous_pi; intro j; unfold shift; split_ifs <;> fun_prop
    have eq : shift y i 0 = y := by funext j; simp [shift]
    rw [← eq] at hn
    simpa only [eq] using (h.continuousAt (x := 0)).tendsto
  have ev : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, shift y i h ∈ S ∧ shift y i (-h) ∈ S := by
    apply eventually_all.mpr; intro i
    have p : ∀ᶠ h : ℝ in 𝓝 0, shift y i h ∈ S := sh i hn
    have negt : Tendsto (fun z : ℝ => -z) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto
    exact p.and (negt.eventually p)
  have lapB (h : ℝ) : ∑ i, (B (shift y i h)+B (shift y i (-h))-2*B y) = 0 := by
    classical
    calc
      _ = ∑ i : Fin (n+1), (2*e*h^2 - if Fin.last n=i then 2*e*d*h^2 else 0) := by
        apply Finset.sum_congr rfl; intro i _; dsimp only [B]; rw [qshift,qshift]; unfold t shift; split_ifs <;> ring
      _ = 0 := by simp [Finset.sum_sub_distrib,d]; ring
  have hle : ∀ᶠ h in 𝓝[>] (0:ℝ), diff u y h ≤ 0 := by
    filter_upwards [ev.filter_mono nhdsWithin_le_nhds] with h hh
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [← lapB h]
    apply Finset.sum_le_sum; intro i _; linarith [get _ (hh i).1,get _ (hh i).2]
  have := le_of_tendsto (hp y hyt) hle
  linarith [(hs y hyt).1,(hs y hyt).2]
