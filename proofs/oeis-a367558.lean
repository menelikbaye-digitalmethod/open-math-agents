import OMAStatements.S_oeis_a367558
import Mathlib

namespace KnightPaths

open Finset Filter
open scoped Topology

abbrev Step := Fin 4
abbrev Point := ℤ × ℤ
abbrev Word (t : ℕ) := Fin t → Step

def zw : Step → Point := ![(-1,2), (2,-1), (1,2), (2,1)]

def zbk (i : Step) : ℕ := if i.val < 2 then 1 else 3

def level (z : Point) : ℤ := z.1+z.2

theorem zei (i : Step) : level (zw i) = (zbk i : ℤ) := by
  fin_cases i <;> decide

theorem zbd (i : Step) : 1 ≤ zbk i ∧ zbk i ≤ 3 := by
  fin_cases i <;> decide

def zc {t : ℕ} (word : Word t) : Point := ∑ i, zw (word i)

def zab {t : ℕ} (word : Word t) : ℕ := ∑ i, zbk (word i)

theorem zai {t : ℕ} (word : Word t) : level (zc word) = zab word := by
  simp only [level, zc, zab, Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib, Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  exact zei (word i)

theorem zad {t : ℕ} (word : Word t) : t ≤ zab word ∧ zab word ≤ 3*t := by
  constructor
  · calc
      t = ∑ _ : Fin t, 1 := by simp
      _ ≤ zab word := sum_le_sum fun i _ => (zbd (word i)).1
  · calc
      zab word ≤ ∑ _ : Fin t, 3 := sum_le_sum fun i _ => (zbd (word i)).2
      _ = 3*t := by simp [mul_comm]

def zd (m : ℕ) : Point := (m,m)

def zs {t : ℕ} (word : Word t) (k : ℕ) (hk : k ≤ t) : Word k :=
  fun i => word ⟨i, i.isLt.trans_le hk⟩

def zdm (m : ℕ) (z : Point) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ≤ m ∧ z.2 ≤ m

instance (m : ℕ) (z : Point) : Decidable (zdm m z) := by unfold zdm; infer_instance

def zdp {t : ℕ} (m : ℕ) (word : Word t) : Prop :=
  ∀ k : Fin (t+1), zdm m (zc (zs word k.val (by omega)))

instance {t m : ℕ} (word : Word t) : Decidable (zdp m word) := by unfold zdp; infer_instance

def zbf (m t : ℕ) : Finset (Word t) :=
  univ.filter fun word => zc word = zd m ∧ zdp m word

/-- Board width is `m+1`, and all paths have length at most `2*m`. -/
def count (m : ℕ) : ℕ := ∑ t ∈ range (2*m+1), (zbf m t).card

theorem path_length_bound {m t : ℕ} {word : Word t} (he : zc word = zd m) :
    t ≤ 2*m ∧ 2*m ≤ 3*t := by
  have hh := zai word
  rw [he] at hh
  have h : zab word = 2*m := by
    simp only [level, zd] at hh
    omega
  exact h ▸ zad word

noncomputable section

def za (r : ℝ) (i : Step) : ℝ := r^zbk i

def zk {t : ℕ} (r : ℝ) (word : Word t) : ℝ := ∏ i, za r (word i)

theorem zcp {t : ℕ} (r : ℝ) (word : Word t) : zk r word = r^zab word := by
  simp only [zk, zab, za, Finset.prod_pow_eq_pow_sum]

theorem zj {t : ℕ} {r : ℝ} (hr : 0 ≤ r) (word : Word t) : 0 ≤ zk r word := by
  rw [zcp]
  exact pow_nonneg hr _

theorem zaf {r : ℝ} (hr : 2*r+2*r^3 = 1) : ∑ i : Step, za r i = 1 := by
  rw [Fin.sum_univ_four]
  norm_num [za, zbk]
  linarith

theorem zej {r : ℝ} (hr : 2*r+2*r^3 = 1) (t : ℕ) : ∑ word : Word t, zk r word = 1 := by
  have h := sum_prod_piFinset (ι := Fin t) (R := ℝ) (univ : Finset Step)
    (fun _ i => za r i)
  simpa [zk, zaf hr] using h

def zv (r : ℝ) (m : ℕ) : ℝ :=
  ∑ t ∈ range (2*m+1), ∑ word ∈ zbf m t, zk r word

theorem zct (r : ℝ) (m : ℕ) : zv r m = r^(2*m)*(count m:ℝ) := by
  unfold zv count
  rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro t _
  calc
    _ = ∑ _ ∈ zbf m t, r^(2*m) := by
      apply sum_congr rfl
      intro word hw
      have he := (mem_filter.mp hw).2.1
      have hh := zai word
      rw [he] at hh
      have h : zab word = 2*m := by simp only [level, zd] at hh; omega
      rw [zcp, h]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem zfw : ∃ r : ℝ, 0 < r ∧ r < 1/2 ∧ 2*r+2*r^3=1 := by
  let f (x : ℝ) := 2*x+2*x^3
  have hc : Continuous f := by dsimp [f]; fun_prop
  have he : (1:ℝ) ∈ Set.Icc (f 0) (f (1/2)) := by norm_num [f]
  obtain ⟨r,⟨h0,h1⟩,hr⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/2 by norm_num)
    hc.continuousOn he
  refine ⟨r,lt_of_le_of_ne h0 ?_,lt_of_le_of_ne h1 ?_,hr⟩
  · intro h
    have hh : r=0 := h.symm
    norm_num [f,hh] at hr
  · intro h
    norm_num [f,h] at hr

theorem zfz {r : ℝ} (h0 : 0 < r) (hr : 2*r+2*r^3=1) :
    (r^2)⁻¹^3-4*(r^2)⁻¹^2-8*(r^2)⁻¹-4=0 := by
  have hs : 4*r^2*(1+r^2)^2=1 := by
    calc
      _ = (2*r+2*r^3)^2 := by ring
      _ = _ := by rw [hr]; norm_num
  apply (mul_right_inj' (show r^6 ≠ 0 by positivity)).mp
  field_simp [h0.ne']
  linear_combination -hs

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def zu (r : ℝ) (t : ℕ) (z : Point) : ℝ :=
  ∑ word : Word t, if zc word = z then zk r word else 0

theorem zet {r : ℝ} (hr : 0 ≤ r) (t : ℕ) (z : Point) : 0 ≤ zu r t z := by
  apply sum_nonneg
  intro w _
  split
  · exact zj hr _
  · exact le_rfl

theorem zas (r : ℝ) (z : Point) : zu r 0 z = if z=0 then 1 else 0 := by
  simp [zu, zc, zk, eq_comm]

theorem zaz (r : ℝ) {t : ℕ} {z : Point} (h : level z < t) : zu r t z = 0 := by
  apply sum_eq_zero
  intro word _
  apply if_neg
  intro he
  have hlevel := zai word
  rw [he] at hlevel
  have hb := (zad word).1
  omega

theorem zfo {t : ℕ} (i : Step) (word : Word t) :
    zc (Fin.cons i word) = zw i+zc word := by
  unfold zc
  rw [Fin.sum_univ_succ]
  simp

theorem zfx {t : ℕ} (r : ℝ) (i : Step) (word : Word t) :
    zk r (Fin.cons i word) = za r i*zk r word := by
  unfold zk
  rw [Fin.prod_univ_succ]
  simp

theorem zfh (r : ℝ) (t : ℕ) (z : Point) :
    zu r (t+1) z = ∑ i : Step, za r i*zu r t (z-zw i) := by
  unfold zu
  calc
    _ = ∑ c : Step × Word t,
        if zc (Fin.cons c.1 c.2) = z then zk r (Fin.cons c.1 c.2) else 0 := by
      refine (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (t+1) => Step) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro word _
      simp only [zfo, zfx,
        show zw i+zc word = z ↔ zc word=z-zw i by rw [eq_sub_iff_add_eq, add_comm]]
      split <;> simp

def zy (r : ℝ) (z : Point) (T : ℕ) : ℝ := ∑ t ∈ range (T+1), zu r t z

theorem zen {r : ℝ} {z : Point} (hz : z ≠ 0) (T : ℕ) :
    zy r z (T+1) = ∑ i : Step, za r i*zy r (z-zw i) T := by
  simp only [zy]
  rw [sum_range_succ', zas, if_neg hz, add_zero]
  simp only [zfh]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]

theorem zdx {r : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) (z : Point) (T : ℕ) :
    zy r z T ≤ 1 := by
  induction T generalizing z with
  | zero =>
    simp only [zy, zero_add, sum_range_one, zas]
    split <;> norm_num
  | succ T ih =>
    by_cases hz : z=0
    · subst z
      have hzero (t : ℕ) (_ : t ∈ range (T+1)) : zu r (t+1) 0=0 :=
        zaz r (by simp [level])
      rw [zy, sum_range_succ', sum_eq_zero hzero, zas]
      simp
    · rw [zen hz]
      calc
        _ ≤ ∑ i : Step, za r i := by
          apply sum_le_sum
          intro i _
          simpa only [mul_one, za] using mul_le_mul_of_nonneg_left (ih (z-zw i))
            (pow_nonneg hr0 (zbk i))
        _ = _ := zaf hr

def zh (r : ℝ) (z : Point) : ℝ := zy r z (level z).toNat

theorem zfe {r : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) (z : Point) :
    zh r z ≤ 1 := zdx hr0 hr _ _

theorem zbv {r : ℝ} (z : Point) (T : ℕ) (hT : (level z).toNat ≤ T) :
    zh r z = zy r z T := by
  unfold zh zy
  apply sum_subset (range_mono (by omega))
  intro t _ ht
  have ht' := Nat.le_of_not_lt (fun h => ht (mem_range.mpr h))
  apply zaz
  omega

abbrev zgb := AddMonoidAlgebra ℝ Point

def zef (r : ℝ) : zgb := ∑ i : Step, AddMonoidAlgebra.single (zw i) (za r i)

theorem zff (r : ℝ) (t : ℕ) (z : Point) :
    (zef r ^ t).coeff z = zu r t z := by
  simp only [zef, sum_pow', Fintype.piFinset_univ, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, zu, zc, zk]
  apply sum_congr rfl
  intro word _
  split <;> simp_all

def zm (c : Step → ℕ) : Point := ∑ i, c i • zw i

def ze (r : ℝ) (c : Step → ℕ) : ℝ :=
  (Nat.multinomial univ c:ℝ) * ∏ i, za r i ^ c i

theorem zes (r : ℝ) (t : ℕ) (z : Point) :
    zu r t z = ∑ c ∈ piAntidiag (univ : Finset Step) t,
      if zm c = z then ze r c else 0 := by
  rw [← zff, zef, sum_pow_eq_sum_piAntidiag]
  have hnsmul (n : ℕ) (f : zgb) : (n • f).coeff = n • f.coeff :=
    map_nsmul AddMonoidAlgebra.coeffAddEquiv n f
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.prod_single, zm, ze, ← nsmul_eq_mul,
    hnsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  apply sum_congr rfl
  intro c _
  split <;> simp_all [nsmul_eq_mul, eq_comm]

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Nat

noncomputable section

def zb (c : Step → ℕ) : ℕ := ∑ i, c i

def zbb (T : ℕ) : Finset (Step → ℕ) :=
  (range (T+1)).biUnion (piAntidiag (univ : Finset Step))

theorem zck {T : ℕ} {c : Step → ℕ} : c ∈ zbb T ↔ zb c ≤ T := by
  simp only [zbb, mem_biUnion, mem_range, mem_piAntidiag, mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨t,ht,hc⟩
    change zb c = t at hc
    omega
  · intro h
    exact ⟨zb c,by omega,rfl⟩

def zz (T : ℕ) (z : Point) : Finset (Step → ℕ) :=
  (zbb T).filter fun c => zm c = z

theorem zdr (c : Step → ℕ) :
    level (zm c) = ∑ i, (c i:ℤ)*(zbk i:ℤ) := by
  simp only [level, zm, Prod.fst_sum, Prod.snd_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  change c i • (zw i).1 + c i • (zw i).2 = (c i:ℤ)*(zbk i:ℤ)
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_add]
  change (c i:ℤ)*level (zw i) = _
  rw [zei]

theorem zak (c : Step → ℕ) :
    (zb c:ℤ) ≤ level (zm c) ∧ level (zm c) ≤ 3*(zb c:ℤ) := by
  rw [zdr]
  simp only [zb, Nat.cast_sum, mul_sum]
  constructor
  · apply sum_le_sum
    intro i _
    have h : (1:ℤ) ≤ (zbk i:ℤ) := by exact_mod_cast (zbd i).1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (c i))
  · apply sum_le_sum
    intro i _
    have h : (zbk i:ℤ) ≤ 3 := by exact_mod_cast (zbd i).2
    simpa only [mul_comm (3:ℤ)] using mul_le_mul_of_nonneg_left h (Int.natCast_nonneg (c i))

theorem zea (r : ℝ) (z : Point) (T : ℕ) :
    zy r z T = ∑ c ∈ zz T z, ze r c := by
  simp only [zy, zes, zz, sum_filter, zbb]
  rw [sum_biUnion]
  intro t _ t' _ hne
  apply disjoint_left.mpr
  intro c h1 h2
  exact hne ((mem_piAntidiag.mp h1).1.symm.trans (mem_piAntidiag.mp h2).1)

theorem zbw (r : ℝ) (z : Point) (T : ℕ) (hT : (level z).toNat ≤ T) :
    zh r z = ∑ c ∈ zz T z, ze r c := by
  rw [zbv z T hT, zea]

theorem zt {r : ℝ} (hr : 0 ≤ r) (c : Step → ℕ) : 0 ≤ ze r c := by
  unfold ze za
  positivity

theorem zfn {r : ℝ} (hr : 0 < r) (c : Step → ℕ) : 0 < ze r c := by
  unfold ze za
  exact mul_pos (by exact_mod_cast Nat.multinomial_pos (s:=univ) (f:=c))
    (prod_pos fun i _ => pow_pos (pow_pos hr _) _)

theorem zfa {r : ℝ} (hr : 2*r+2*r^3=1) (t : ℕ) :
    ∑ c ∈ piAntidiag (univ : Finset Step) t, ze r c = 1 := by
  rw [show (∑ c ∈ piAntidiag (univ : Finset Step) t, ze r c) =
    (∑ i : Step, za r i)^t by symm; exact sum_pow_eq_sum_piAntidiag _ _ _]
  rw [zaf hr, one_pow]

def zo (c : Step → ℕ) (i : Step) : Step → ℕ := Function.update c i (c i+1)

theorem zax (c : Step → ℕ) (i : Step) : zb (zo c i) = zb c+1 := by
  unfold zb zo
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  have h := add_sum_erase (univ : Finset Step) c (mem_univ i)
  omega

theorem endpoint_increment (c : Step → ℕ) (i : Step) :
    zm (zo c i) = zm c+zw i := by
  unfold zm zo
  simp_rw [Function.apply_update (fun i n => n • zw i)]
  rw [sum_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, add_nsmul, one_nsmul]
  rw [← add_sum_erase (univ : Finset Step) (fun j => c j • zw j) (mem_univ i)]
  abel

private theorem zcl (c : Step → ℕ) (i : Step) :
    (∏ j, (zo c i j)!) = (c i+1)*∏ j, (c j)! := by
  have hf : (fun j => (zo c i j)!) = Function.update (fun j => (c j)!) i ((c i+1)!) := by
    funext j
    exact Function.apply_update (fun _ : Step => Nat.factorial) c i (c i+1) j
  rw [hf]
  rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, Nat.factorial_succ]
  rw [mul_assoc, mul_prod_erase (univ : Finset Step) (fun j => (c j)!) (mem_univ i)]

private theorem zbr (r : ℝ) (c : Step → ℕ) (i : Step) :
    (∏ j, za r j ^ zo c i j) = za r i*∏ j, za r j ^ c j := by
  unfold zo
  simp_rw [Function.apply_update (fun j n => za r j ^ n)]
  rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase, pow_succ', mul_assoc,
    mul_prod_erase (univ : Finset Step) (fun j => za r j ^ c j) (mem_univ i)]

private theorem zdd (c : Step → ℕ) (i : Step) :
    (c i+1)*Nat.multinomial univ (zo c i) = (zb c+1)*Nat.multinomial univ c := by
  let P := ∏ j, (c j)!
  have hP : 0 < P := by dsimp [P]; positivity
  have h₀ := Nat.multinomial_spec (s := (univ : Finset Step)) (f := c)
  have h₁ := Nat.multinomial_spec (s := (univ : Finset Step)) (f := zo c i)
  change P*Nat.multinomial univ c = (zb c)! at h₀
  change _ = (zb (zo c i))! at h₁
  rw [zcl, zax, Nat.factorial_succ, ← h₀] at h₁
  apply Nat.eq_of_mul_eq_mul_left hP
  dsimp [P] at h₁ ⊢
  simpa only [mul_assoc, mul_comm, mul_left_comm] using h₁

theorem zbc (r : ℝ) (c : Step → ℕ) (i : Step) :
    ((c i:ℝ)+1)*ze r (zo c i) =
      (((zb c:ℝ)+1)*za r i)*ze r c := by
  have h : ((c i:ℝ)+1)*(Nat.multinomial univ (zo c i):ℝ) =
      ((zb c:ℝ)+1)*(Nat.multinomial univ c:ℝ) := by
    exact_mod_cast zdd c i
  unfold ze
  rw [zbr]
  linear_combination (za r i*∏ j, za r j^c j)*h

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Topology

noncomputable section

def zaj (r : ℝ) (f : Step → ℝ) (u : ℝ) : ℝ := ∑ i, za r i*Real.exp (u*f i)

theorem zfi {r : ℝ} (hr : 0 < r) (f : Step → ℝ) (u : ℝ) : 0 < zaj r f u := by
  apply sum_pos
  · intro i _
    exact mul_pos (pow_pos hr _) (Real.exp_pos _)
  · exact ⟨0, mem_univ _⟩

theorem zeb {r : ℝ} (hr : 2*r+2*r^3=1) (f : Step → ℝ)
    (hmean : ∑ i, za r i*f i < 0) : ∃ u : ℝ, 0 < u ∧ zaj r f u < 1 := by
  have hd : HasDerivAt (zaj r f) (∑ i, za r i*f i) 0 := by
    unfold zaj
    apply HasDerivAt.fun_sum
    intro i _
    have h := (((hasDerivAt_id (0:ℝ)).mul_const (f i)).exp).const_mul (za r i)
    simpa only [id_eq, zero_mul, Real.exp_zero, mul_one, one_mul] using h
  have hz : zaj r f 0 = 1 := by simp [zaj, zaf hr]
  have he := hd.tendsto_slope_zero_right.eventually_lt_const hmean
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨u,hu,hv⟩ := (hmem.and he).exists
  refine ⟨u,hu,?_⟩
  simp only [zero_add, hz, smul_eq_mul] at hv
  exact sub_neg.mp (neg_of_mul_neg_right hv (inv_pos.mpr hu).le)

def zbj {t : ℕ} (f : Step → ℝ) (word : Word t) : ℝ := ∑ i, f (word i)

theorem zdi (r : ℝ) (f : Step → ℝ) (u : ℝ) (t : ℕ) :
    ∑ word : Word t, zk r word*Real.exp (u*zbj f word) = zaj r f u ^ t := by
  simp only [zbj, zk, mul_sum, Real.exp_sum, ← prod_mul_distrib]
  have h := sum_prod_piFinset (ι := Fin t) (R := ℝ) (univ : Finset Step)
    (fun _ i => za r i*Real.exp (u*f i))
  simpa [zaj] using h

theorem zbg {r : ℝ} (hr : 0 ≤ r) {f : Step → ℝ} {u bound : ℝ}
    (hu : 0 ≤ u) {t : ℕ} (s : Finset (Word t)) (hs : ∀ w ∈ s, bound ≤ zbj f w) :
    (∑ w ∈ s, zk r w) ≤ Real.exp (-u*bound)*zaj r f u ^ t := by
  have he : 0 < Real.exp (u*bound) := Real.exp_pos _
  have hw : (∑ w ∈ s, zk r w)*Real.exp (u*bound) ≤ zaj r f u ^ t := by
    rw [sum_mul, ← zdi]
    calc
      _ ≤ ∑ w ∈ s, zk r w*Real.exp (u*zbj f w) := by
        apply sum_le_sum
        intro w hw'
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs w hw') hu)) (zj hr w)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro w _ _
        exact mul_nonneg (zj hr w) (Real.exp_nonneg _)
  calc
    _ ≤ zaj r f u ^ t / Real.exp (u*bound) := (le_div_iff₀ he).mpr hw
    _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg, neg_mul, mul_comm]

def zao (f : Step → ℝ) (c : Step → ℕ) : ℝ := ∑ i, (c i:ℝ)*f i

theorem zda (r : ℝ) (f : Step → ℝ) (u : ℝ) (t : ℕ) :
    ∑ c ∈ piAntidiag (univ : Finset Step) t, ze r c*Real.exp (u*zao f c) =
      zaj r f u ^ t := by
  rw [zaj, sum_pow_eq_sum_piAntidiag]
  apply sum_congr rfl
  intro c _
  unfold ze zao
  rw [mul_sum, Real.exp_sum, mul_assoc, ← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [mul_pow, mul_left_comm u, Real.exp_nat_mul]

theorem zep {r : ℝ} (hr : 0 ≤ r) {f : Step → ℝ} (u : ℝ) {t : ℕ}
    (s : Finset (Step → ℕ)) (hsubset : s ⊆ piAntidiag (univ : Finset Step) t)
    (hu : 0 ≤ u) (hs : ∀ c ∈ s, 0 ≤ zao f c) :
    (∑ c ∈ s, ze r c) ≤ zaj r f u ^ t := by
  have hn (c : Step → ℕ) : 0 ≤ ze r c := by
    unfold ze za
    positivity
  calc
    _ ≤ ∑ c ∈ s, ze r c*Real.exp (u*zao f c) := by
      apply sum_le_sum
      intro c hc
      exact le_mul_of_one_le_right (hn c) (Real.one_le_exp (mul_nonneg hu (hs c hc)))
    _ ≤ _ := by
      rw [← zda]
      apply sum_le_sum_of_subset_of_nonneg hsubset
      intro c _ _
      exact mul_nonneg (hn c) (Real.exp_nonneg _)

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def zx (r η : ℝ) (c : Step → ℕ) : Prop :=
  ∀ i, |(c i:ℝ)-za r i*(zb c:ℝ)| ≤ η*(zb c:ℝ)

instance (r η : ℝ) (c : Step → ℕ) : Decidable (zx r η c) := by classical unfold zx; infer_instance

theorem zap {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (i : Step) :
    0 < za r i ∧ r^3 ≤ za r i ∧ za r i ≤ 1 := by
  unfold za
  refine ⟨pow_pos hr0 _,pow_le_pow_of_le_one hr0.le hr1 (zbd i).2,pow_le_one₀ hr0.le hr1⟩

theorem zfv {r A η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 < A)
    (hscale : 4*A*η ≤ (A-1)*r^3) (c : Step → ℕ) (hc : zx r η c)
    (hlarge : 1 ≤ η*(zb c:ℝ)) (i : Step) :
    ze r (zo c i) ≤ A*ze r c ∧
      ze r c ≤ A*ze r (zo c i) := by
  let a : ℝ := (c i:ℝ)+1
  let b : ℝ := ((zb c:ℝ)+1)*za r i
  have hprob := zap hr0 hr1 i
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := mul_pos (by positivity) hprob.1
  have hdev : |a-b| ≤ 2*η*(zb c:ℝ) := by
    have he : a-b=((c i:ℝ)-za r i*(zb c:ℝ))+(1-za r i) := by
      dsimp [a,b]
      ring
    rw [he]
    have h := abs_add_le ((c i:ℝ)-za r i*(zb c:ℝ)) (1-za r i)
    rw [abs_of_nonneg (sub_nonneg.mpr hprob.2.2)] at h
    linarith [hc i,hprob.1.le]
  have hy : r^3*(zb c:ℝ) ≤ b := by
    calc
      _ ≤ za r i*(zb c:ℝ) := mul_le_mul_of_nonneg_right hprob.2.1 (Nat.cast_nonneg _)
      _ ≤ _ := by dsimp [b]; linarith [hprob.1.le]
  have hsafe : A*|a-b| ≤ (A-1)*b := by
    have h₁ := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α:=ℝ) (zb c))
    have h₂ := mul_le_mul_of_nonneg_left hdev (lt_trans zero_lt_one hA).le
    have h₃ := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hA.le)
    have h₄ : 0 ≤ A*|a-b| := mul_nonneg (lt_trans zero_lt_one hA).le (abs_nonneg _)
    linarith
  have hab : a ≤ A*b := by
    have h₁ := mul_le_mul_of_nonneg_right hA.le (abs_nonneg (a-b))
    linarith [(le_abs_self (a-b))]
  have hba : b ≤ A*a := by
    have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs (a-b)) (lt_trans zero_lt_one hA).le
    linarith
  have hstep : a*ze r (zo c i) = b*ze r c := zbc r c i
  constructor
  · apply le_of_mul_le_mul_left _ ha
    calc
      _ = b*ze r c := hstep
      _ ≤ (A*a)*ze r c := mul_le_mul_of_nonneg_right hba (zt hr0.le c)
      _ = _ := by ring
  · apply le_of_mul_le_mul_left _ hb
    calc
      _ = a*ze r (zo c i) := hstep.symm
      _ ≤ (A*b)*ze r (zo c i) :=
        mul_le_mul_of_nonneg_right hab (zt hr0.le _)
      _ = _ := by ring

theorem zfk (c extra : Step → ℕ) : zb (c+extra) = zb c+zb extra := by
  simp [zb,sum_add_distrib]

theorem zav (c : Step → ℕ) (i : Step) : c i ≤ zb c := by
  exact single_le_sum (fun i _ => Nat.zero_le (c i)) (mem_univ i)

theorem zft {r η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hη : 0 ≤ η)
    {c extra : Step → ℕ} (hc : zx r (η/2) c)
    (he : (zb extra:ℝ) ≤ η/4*(zb c:ℝ)) : zx r η (c+extra) := by
  intro i
  rw [zfk]
  simp only [Pi.add_apply, Nat.cast_add]
  have hi : (extra i:ℝ) ≤ (zb extra:ℝ) := by exact_mod_cast zav extra i
  have hp := zap hr0 hr1 i
  rw [show (c i:ℝ)+(extra i:ℝ)-za r i*((zb c:ℝ)+(zb extra:ℝ)) =
    ((c i:ℝ)-za r i*(zb c:ℝ))+((extra i:ℝ)-za r i*(zb extra:ℝ)) by ring]
  have hb : |(extra i:ℝ)-za r i*(zb extra:ℝ)| ≤ 2*(zb extra:ℝ) := by
    apply abs_le.mpr
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (extra i),
      mul_nonneg hp.1.le (Nat.cast_nonneg (α:=ℝ) (zb extra)),
      mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (zb extra)) hp.2.2]
  exact (abs_add_le _ _).trans (by linarith [hc i,mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (zb extra))])

private def zdw (c : Step → ℕ) (i : Step) : Step → ℕ := Function.update c i (c i-1)

private theorem zdq {c : Step → ℕ} {i : Step} (hi : 0 < c i) :
    zo (zdw c i) i = c := by
  funext j
  by_cases h : j=i
  · subst j
    simp [zo,zdw, Nat.sub_add_cancel hi]
  · simp [zo,zdw,Function.update_of_ne h]

theorem zcg {r A η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 < A)
    (hη : 0 ≤ η) (hscale : 4*A*η ≤ (A-1)*r^3)
    {c : Step → ℕ} (hc : zx r (η/2) c) (hlarge : 1 ≤ η*(zb c:ℝ))
    {extra : Step → ℕ} (he : (zb extra:ℝ) ≤ η/4*(zb c:ℝ)) :
    ze r (c+extra) ≤ A^(zb extra)*ze r c ∧
      ze r c ≤ A^(zb extra)*ze r (c+extra) := by
  generalize hN : zb extra = N
  induction N using Nat.strong_induction_on generalizing extra with
  | h N ih =>
    by_cases hN0 : N = 0
    · have heq : extra = 0 := by
        funext i
        have := zav extra i
        simp only [Pi.zero_apply]
        omega
      simp [heq,hN0]
    have hi : ∃ i, 0 < extra i := by
      by_contra! h
      have heq : extra = 0 := by funext i; exact Nat.eq_zero_of_le_zero (h i)
      exact hN0 (by simpa [heq,zb] using hN.symm)
    obtain ⟨i,hi⟩ := hi
    let e := zdw extra i
    have hei : zo e i = extra := zdq hi
    have hlen : zb e+1=N := by rw [← zax, hei, hN]
    have he' : (zb e:ℝ) ≤ η/4*(zb c:ℝ) := by
      apply le_trans _ he
      exact_mod_cast (show zb e ≤ zb extra by omega)
    have hlarge' : 1 ≤ η*(zb (c+e):ℝ) := by
      rw [zfk,Nat.cast_add]
      linarith [mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (zb e))]
    have hstep : zo (c+e) i = c+extra := by
      rw [← hei]
      funext j
      by_cases hj : j=i
      · subst j
        simp [zo,Nat.add_assoc]
      · simp [zo,Function.update_of_ne hj]
    have hu := zfv hr0 hr1 hA hscale (c+e) (zft hr0 hr1 hη hc he') hlarge' i
    rw [hstep] at hu
    have hsmall := ih (zb e) (by omega) he' rfl
    rw [← hlen,pow_succ]
    have hA0 : 0 ≤ A := by linarith
    constructor
    · exact hu.1.trans (by
        have h := mul_le_mul_of_nonneg_left hsmall.1 hA0
        simpa only [mul_assoc,mul_left_comm,mul_comm] using h)
    · refine hsmall.2.trans ?_
      have h := mul_le_mul_of_nonneg_left hu.2 (pow_nonneg hA0 (zb e))
      simpa only [mul_assoc] using h

def zp (c d : Step → ℕ) : ℕ := ∑ i, ((c i-d i)+(d i-c i))

theorem zec (c d : Step → ℕ) (i : Step) :
    (((c i-d i)+(d i-c i):ℕ):ℝ) = |(c i:ℝ)-(d i:ℝ)| := by
  rcases le_total (d i) (c i) with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem zbp (c d : Step → ℕ) :
    (zp c d:ℝ) = ∑ i, |(c i:ℝ)-(d i:ℝ)| := by
  simp only [zp,Nat.cast_sum,zec]

theorem zcj (c d : Step → ℕ) (i : Step) :
    |(c i:ℝ)-(d i:ℝ)| ≤ (zp c d:ℝ) := by
  rw [zbp]
  exact single_le_sum (fun j _ => abs_nonneg ((c j:ℝ)-(d j:ℝ))) (mem_univ i)

theorem zbs (c d : Step → ℕ) :
    |(zb c:ℝ)-(zb d:ℝ)| ≤ (zp c d:ℝ) := by
  rw [zbp]
  simp only [zb,Nat.cast_sum,← sum_sub_distrib]
  simpa only [Real.norm_eq_abs] using norm_sum_le (univ : Finset Step)
    (fun i => (c i:ℝ)-(d i:ℝ))

theorem zdl {r A η : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hA : 1 < A)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hscale : 4*A*η ≤ (A-1)*r^3)
    {c d : Step → ℕ} (hc : zx r (η/4) c) (hlarge : 2 ≤ η*(zb c:ℝ))
    (hdist : (zp c d:ℝ) ≤ η/32*(zb c:ℝ)) :
    ze r d ≤ A^zp c d*ze r c ∧
      ze r c ≤ A^zp c d*ze r d := by
  have hl := abs_le.mp (zbs c d)
  have hlower : (zb c:ℝ)/2 ≤ (zb d:ℝ) := by
    have hlt := mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α:=ℝ) (zb c))
    linarith
  have hstrong : (15/16)*(zb c:ℝ) ≤ (zb d:ℝ) := by
    have hlt := mul_le_mul_of_nonneg_right hη1 (Nat.cast_nonneg (α:=ℝ) (zb c))
    linarith
  have hd : zx r (η/2) d := by
    intro i
    have hp := zap hr0 hr1 i
    have hcmp := zcj c d i
    have hmul : za r i*|(zb c:ℝ)-(zb d:ℝ)| ≤ (zp c d:ℝ) :=
      (mul_le_of_le_one_left (abs_nonneg _) hp.2.2).trans (zbs c d)
    have hdiff : (d i:ℝ)-za r i*(zb d:ℝ) =
        (-( (c i:ℝ)-(d i:ℝ)) + ((c i:ℝ)-za r i*(zb c:ℝ))) +
          za r i*((zb c:ℝ)-(zb d:ℝ)) := by ring
    rw [hdiff]
    have H := abs_add_le (-( (c i:ℝ)-(d i:ℝ)) + ((c i:ℝ)-za r i*(zb c:ℝ)))
      (za r i*((zb c:ℝ)-(zb d:ℝ)))
    rw [abs_mul,abs_of_nonneg hp.1.le] at H
    have H' := abs_add_le (-( (c i:ℝ)-(d i:ℝ))) ((c i:ℝ)-za r i*(zb c:ℝ))
    rw [abs_neg] at H'
    have hstrong' := mul_le_mul_of_nonneg_left hstrong hη
    linarith [hc i]
  let fromC := d-c
  let fromD := c-d
  have hLengths : zb fromC+zb fromD = zp c d := by
    simp [fromC,fromD,zb,zp,sum_add_distrib,add_comm]
  have hSame : c+fromC = d+fromD := by
    funext i
    dsimp [fromC,fromD]
    omega
  have heC : (zb fromC:ℝ) ≤ η/4*(zb c:ℝ) := by
    have hLengthsR := congrArg (fun x : ℕ => (x:ℝ)) hLengths
    push_cast at hLengthsR
    linarith [Nat.cast_nonneg (α:=ℝ) (zb fromD),
      mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (zb c))]
  have heD : (zb fromD:ℝ) ≤ η/4*(zb d:ℝ) := by
    have hLengthsR := congrArg (fun x : ℕ => (x:ℝ)) hLengths
    push_cast at hLengthsR
    have h := mul_le_mul_of_nonneg_left hlower hη
    linarith [Nat.cast_nonneg (α:=ℝ) (zb fromC),
      mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (zb c))]
  have hc' : zx r (η/2) c := by
    intro i
    exact (hc i).trans (by linarith [mul_nonneg hη (Nat.cast_nonneg (α:=ℝ) (zb c))])
  have hdlarge : 1 ≤ η*(zb d:ℝ) := by
    have := mul_le_mul_of_nonneg_left hlower hη
    linarith
  have hcC := zcg hr0 hr1 hA hη hscale hc' (by linarith) heC
  have hcD := zcg hr0 hr1 hA hη hscale hd hdlarge heD
  rw [hSame] at hcC
  have hA0 : (0:ℝ) ≤ A := by linarith
  rw [← hLengths,pow_add]
  constructor
  · exact hcD.2.trans (by
      have h := mul_le_mul_of_nonneg_left hcC.1 (pow_nonneg hA0 (zb fromD))
      simpa only [mul_assoc,mul_comm,mul_left_comm] using h)
  · exact hcC.2.trans (by
      have h := mul_le_mul_of_nonneg_left hcD.1 (pow_nonneg hA0 (zb fromC))
      simpa only [mul_assoc] using h)

end
end KnightPaths

namespace KnightPaths

open Finset Filter

noncomputable section

private theorem zga {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1)
    {t : ℕ} (ht : 0 < t) {c : Step → ℕ} (hc : zb c=t)
    (hm : ∀ d : Step → ℕ, zb d=t → ze r d ≤ ze r c) :
    ∀ j, |(c j:ℝ)-za r j*(t:ℝ)| ≤ 3 := by
  have hprob (i : Step) : 0 < za r i := pow_pos hr0 _
  have hi : ∃ i, za r i*(t:ℝ) ≤ (c i:ℝ) := by
    by_contra! h
    have hs := sum_lt_sum_of_nonempty (s:=(univ : Finset Step)) univ_nonempty (fun i _ => h i)
    rw [← sum_mul,zaf hr,one_mul,← Nat.cast_sum] at hs
    change (zb c:ℝ) < t at hs
    rw [hc] at hs
    exact (lt_irrefl _ hs)
  obtain ⟨i,hi⟩ := hi
  have hci : 0 < c i := by
    have h := (mul_pos (hprob i) (by exact_mod_cast ht)).trans_le hi
    exact_mod_cast h
  let e := Function.update c i (c i-1)
  have he : zo e i=c := by
    funext j
    by_cases hj : j=i
    · subst j
      simp [zo,e,Nat.sub_add_cancel hci]
    · simp [zo,e,Function.update_of_ne hj]
  have ht' : zb e+1=t := by rw [← zax,he,hc]
  have hlower (j : Step) : za r j*(t:ℝ)-1 ≤ (c j:ℝ) := by
    by_cases hj : j=i
    · subst j
      linarith
    have hw := hm (zo e j) (by rw [zax,ht'])
    have hI := zbc r e i
    have hJ := zbc r e j
    have hcast : (zb e:ℝ)+1=(t:ℝ) := by exact_mod_cast ht'
    have hcCast : (e i:ℝ)+1=(c i:ℝ) := by
      have hn : e i+1=c i := by simp [e,Nat.sub_add_cancel hci]
      exact_mod_cast hn
    have heJ : e j=c j := by simp [e,Function.update_of_ne hj]
    rw [he,hcast,hcCast] at hI
    rw [hcast,heJ] at hJ
    have hcross : ((c i:ℝ)*za r j)*ze r c =
        (((c j:ℝ)+1)*za r i)*ze r (zo e j) := by
      linear_combination za r j*hI-za r i*hJ
    have hmul := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (by positivity : 0 ≤ (c j:ℝ)+1) (hprob i).le)
    rw [← hcross] at hmul
    have hjp := le_of_mul_le_mul_right hmul (zfn hr0 c)
    have h := (mul_le_mul_of_nonneg_right hi (hprob j).le).trans hjp
    have h' : (za r j*(t:ℝ))*za r i ≤ ((c j:ℝ)+1)*za r i := by
      simpa only [mul_assoc,mul_left_comm,mul_comm] using h
    linarith [le_of_mul_le_mul_right h' (hprob i)]
  intro j
  apply abs_le.mpr
  refine ⟨by linarith [hlower j],?_⟩
  let S := (univ : Finset Step).erase j
  have hS : S.card = 3 := by simp [S,card_erase_of_mem]
  have hpSum := add_sum_erase (univ : Finset Step) (za r) (mem_univ j)
  have hcSum : (c j:ℝ)+(∑ i ∈ S, (c i:ℝ)) = (t:ℝ) := by
    have h : c j+(∑ i ∈ S, c i) = t :=
      (add_sum_erase (univ : Finset Step) c (mem_univ j)).trans hc
    exact_mod_cast h
  rw [zaf hr] at hpSum
  have hlowerSum : (∑ i ∈ S, (za r i*(t:ℝ)-1)) ≤ ∑ i ∈ S, (c i:ℝ) :=
    sum_le_sum (fun i _ => hlower i)
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, hS, Nat.cast_ofNat,mul_one] at hlowerSum
  change za r j+∑ i ∈ S, za r i = 1 at hpSum
  linarith [congrArg (fun v : ℝ => v*(t:ℝ)) hpSum]

private theorem zgc {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) {t : ℕ} (ht : 0 < t) :
    ∃ c : Step → ℕ, zb c=t ∧
      (∀ j, |(c j:ℝ)-za r j*(t:ℝ)| ≤ 3) ∧
      1/((t:ℝ)+1)^4 ≤ ze r c := by
  let S := piAntidiag (univ : Finset Step) t
  have hS : S.Nonempty := by
    refine ⟨fun i => if i=0 then t else 0,?_⟩
    simp [S,mem_piAntidiag,sum_ite_eq']
  obtain ⟨c,hc,hmax⟩ := exists_max_image S (ze r) hS
  have hct : zb c=t := (mem_piAntidiag.mp hc).1
  have hm (d : Step → ℕ) (hd : zb d=t) : ze r d ≤ ze r c := by
    apply hmax d
    exact mem_piAntidiag.mpr ⟨hd,fun _ _ => mem_univ _⟩
  refine ⟨c,hct,zga hr0 hr ht hct hm,?_⟩
  let box := Fintype.piFinset (fun _ : Step => range (t+1))
  have hsub : S ⊆ box := by
    intro d hd
    apply Fintype.mem_piFinset.mpr
    intro i
    have h := (zav d i).trans_eq (mem_piAntidiag.mp hd).1
    exact mem_range.mpr (by omega)
  have hcard : S.card ≤ (t+1)^4 := by
    apply (card_le_card hsub).trans
    simp [box,Fintype.card_piFinset]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (1:ℝ) = ∑ d ∈ S, ze r d := (zfa hr t).symm
    _ ≤ ∑ _d ∈ S, ze r c := sum_le_sum (fun d hd => hmax d hd)
    _ = (S.card:ℝ)*ze r c := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      have hd : (S.card:ℝ) ≤ ((t:ℝ)+1)^4 := by exact_mod_cast hcard
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (zt hr0.le c)

private theorem zfb {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (m : ℕ) :
    ∃ c : Step → ℕ, zm c=zd m ∧
      (∀ i, |(c i:ℝ)-za r i*(zb c:ℝ)| ≤ 3) := by
  let s := r^3
  have hs0 : 0 < s := pow_pos hr0 _
  have hs1 : s < 1/2 := by have := pow_lt_pow_left₀ hr1 hr0.le (by decide : 3≠0); norm_num at this; linarith
  let x := s*(m:ℝ)/(r+3*s)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  let d := ⌊x⌋₊
  have hd : (d:ℝ) ≤ x := Nat.floor_le hx0
  have hdx : x < (d:ℝ)+1 := Nat.lt_floor_add_one x
  have hden : 0 < r+3*s := by positivity
  have hx : x*(r+3*s) = s*(m:ℝ) := by
    dsimp [x]
    field_simp [hden.ne']
  have hprod : (0:ℝ) ≤ r*x := mul_nonneg hr0.le hx0
  have hd3 : 3*d ≤ m := by
    have hd' : (3:ℝ)*(d:ℝ) ≤ m := by
      by_contra! h
      have H := mul_lt_mul_of_pos_left (h.trans_le (mul_le_mul_of_nonneg_left hd (by norm_num))) hs0
      nlinarith
    exact_mod_cast hd'
  let a := m-3*d
  let c : Step → ℕ := ![a,a,d,d]
  have he : a+3*d=m := Nat.sub_add_cancel hd3
  have hez : (a:ℤ)+3*(d:ℤ)=(m:ℤ) := by exact_mod_cast he
  have ht : zb c=2*(a+d) := by simp [zb,c,Fin.sum_univ_four]; omega
  have htm : (zb c:ℝ)=2*((a:ℝ)+(d:ℝ)) := by exact_mod_cast ht
  have htm' : (zb c:ℝ)=2*(m:ℝ)-4*(d:ℝ) := by
    have h : (a:ℝ)+3*(d:ℝ)=(m:ℝ) := by exact_mod_cast he
    linarith
  refine ⟨c,?_ ,?_⟩
  · apply Prod.ext <;> simp [zm,zd,c,zw,Fin.sum_univ_four] <;> omega
  · have hsDef : 2*r+2*s=1 := hr
    have hlong : (d:ℝ)-s*(zb c:ℝ)=2*(r+3*s)*((d:ℝ)-x) := by
      rw [htm']
      linear_combination 2*hx-(d:ℝ)*hsDef
    have hld : |(d:ℝ)-s*(zb c:ℝ)| ≤ 3 := by
      rw [hlong,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(r+3*s))]
      have habs : |(d:ℝ)-x| ≤ 1 := by rw [abs_of_nonpos (sub_nonpos.mpr hd)]; linarith
      have H := mul_le_of_le_one_right (by positivity : 0 ≤ 2*(r+3*s)) habs
      linarith
    have hshort : (a:ℝ)-r*(zb c:ℝ)=-((d:ℝ)-s*(zb c:ℝ)) := by
      rw [htm]
      linear_combination -((a:ℝ)+(d:ℝ))*hsDef
    have hsd : |(a:ℝ)-r*(zb c:ℝ)| ≤ 3 := by rwa [hshort,abs_neg]
    intro i
    fin_cases i
    · simpa [c,za,zbk] using hsd
    · simpa [c,za,zbk] using hsd
    · simpa [c,za,zbk,s] using hld
    · simpa [c,za,zbk,s] using hld

theorem zbh {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    ∀ᶠ m : ℕ in atTop, 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4) ≤ zh r (zd m) := by
  let η := r^3/16
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by
    have := pow_le_one₀ hr0.le (by linarith : r ≤ 1) (n := 3)
    dsimp [η]
    linarith
  have hscale : 4*2*η ≤ (2-1)*r^3 := by dsimp [η]; linarith [pow_nonneg hr0.le 3]
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually_ge_atTop (2400/η),eventually_ge_atTop (1:ℕ)] with m hm hm1
  obtain ⟨c,hc,hclose⟩ := zfb hr0 hr1 hr m
  let t := zb c
  have htBounds := zak c
  rw [hc] at htBounds
  have hlo : (m:ℝ) ≤ 3*(t:ℝ) := by
    simp only [level,zd] at htBounds
    have hh : m≤3*t := by dsimp [t]; omega
    exact_mod_cast hh
  have ht : 0 < t := by
    have hmr : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hz : 0 < (t:ℝ) := by linarith
    exact_mod_cast hz
  have htup : t ≤ 2*m := by
    simp only [level,zd] at htBounds
    dsimp [t]
    omega
  have hlarge : 800 ≤ η*(t:ℝ) := by
    have h := (div_le_iff₀ hη).mp hm
    have := mul_le_mul_of_nonneg_right hlo hη.le
    linarith
  obtain ⟨d,hdt,hmode,hmass⟩ := zgc hr0 hr ht
  have hnear : zx r (η/4) c := by
    intro i
    exact (hclose i).trans (by linarith)
  have hdist : zp c d ≤ 24 := by
    have hpoint (i : Step) : |(c i:ℝ)-(d i:ℝ)| ≤ 6 := by
      have h := abs_sub_le (c i:ℝ) (za r i*(t:ℝ)) (d i:ℝ)
      rw [abs_sub_comm (za r i*(t:ℝ)) (d i:ℝ)] at h
      linarith [hmode i,hclose i]
    have h := sum_le_sum (s:=(univ : Finset Step)) (fun i _ => hpoint i)
    rw [← zbp] at h
    norm_num at h
    exact_mod_cast h
  have hdist' : (zp c d:ℝ) ≤ η/32*(t:ℝ) := by
    have h : (zp c d:ℝ) ≤ 24 := by exact_mod_cast hdist
    linarith
  have hC := (zdl hr0 (by linarith) (by norm_num : (1:ℝ)<2)
    hη.le hη1 hscale hnear (by linarith) hdist').1
  have hbound : 1/((t:ℝ)+1)^4 ≤ (2:ℝ)^24*ze r c := by
    refine hmass.trans (hC.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hdist) (zt hr0.le c)
  have hMass : ze r c ≤ zh r (zd m) := by
    rw [zbw r _ (2*m) (by simp [zd,level]; omega)]
    exact single_le_sum (fun x _ => zt hr0.le x)
      (mem_filter.mpr ⟨zck.mpr htup,hc⟩)
  have hpow : ((t:ℝ)+1)^4 ≤ (2*(m:ℝ)+1)^4 := by
    apply pow_le_pow_left₀ (by positivity)
    have := (show (t:ℝ) ≤ 2*(m:ℝ) by exact_mod_cast htup)
    linarith
  have hden : 0 < (2:ℝ)^24 := by positivity
  apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^24*(2*(m:ℝ)+1)^4)).mpr
  have h₁ := (div_le_iff₀ (by positivity : 0 < ((t:ℝ)+1)^4)).mp hbound
  refine h₁.trans ?_
  have h₂ := mul_le_mul hMass hpow (by positivity : 0 ≤ ((t:ℝ)+1)^4)
    ((zt hr0.le c).trans hMass)
  simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_left h₂ hden.le

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

private def zfj (b : Bool) : ℝ := if b then 1 else -1

private def zan (r η : ℝ) (key : Step × Bool) (j : Step) : ℝ :=
  zfj key.2*((if j=key.1 then (1:ℝ) else 0)-za r key.1)-η

private theorem zew {r : ℝ} (hr : 2*r+2*r^3=1) (η : ℝ) (key : Step × Bool) :
    ∑ j, za r j*zan r η key j = -η := by
  have hterm (j : Step) : za r j*zan r η key j =
      zfj key.2*(if j=key.1 then za r j else 0)-
        (zfj key.2*za r key.1+η)*za r j := by
    unfold zan
    split <;> ring
  simp only [hterm,sum_sub_distrib,← mul_sum,zaf hr,mul_one]
  rw [sum_ite_eq']
  simp

private theorem zcv (r η : ℝ) (key : Step × Bool) (c : Step → ℕ) :
    zao (zan r η key) c =
      zfj key.2*((c key.1:ℝ)-za r key.1*(zb c:ℝ))-η*(zb c:ℝ) := by
  have hterm (j : Step) : (c j:ℝ)*zan r η key j =
      zfj key.2*(if j=key.1 then (c j:ℝ) else 0)-
        (zfj key.2*za r key.1+η)*(c j:ℝ) := by
    unfold zan
    split <;> ring
  simp only [zao,hterm,sum_sub_distrib,← mul_sum,zb,Nat.cast_sum]
  rw [sum_ite_eq']
  simp
  ring

private theorem zdh {r η : ℝ} {c : Step → ℕ} (hc : ¬ zx r η c) :
    ∃ key : Step × Bool, 0 ≤ zao (zan r η key) c := by
  unfold zx at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  by_cases h : za r i*(zb c:ℝ) ≤ (c i:ℝ)
  · refine ⟨(i,true),?_⟩
    rw [zcv]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hi
    change 0 ≤ (1:ℝ)*((c i:ℝ)-za r i*(zb c:ℝ))-η*(zb c:ℝ)
    linarith
  · refine ⟨(i,false),?_⟩
    rw [zcv]
    rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))] at hi
    change 0 ≤ (-1:ℝ)*((c i:ℝ)-za r i*(zb c:ℝ))-η*(zb c:ℝ)
    linarith

theorem zeq {r η : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) (hη : 0 < η) :
    ∃ rate : ℝ, 0 < rate ∧ rate < 1 ∧ ∀ t : ℕ,
      (∑ c ∈ (piAntidiag (univ : Finset Step) t).filter (fun c => ¬zx r η c), ze r c)
        ≤ 8*rate^t := by
  classical
  have hs (key : Step × Bool) : ∃ u : ℝ, 0 < u ∧ zaj r (zan r η key) u < 1 := by
    apply zeb hr
    rw [zew hr]
    linarith
  choose u hu hu1 using hs
  let M : Step × Bool → ℝ := fun key => zaj r (zan r η key) (u key)
  let rate := (univ : Finset (Step × Bool)).sup' univ_nonempty M
  have hM (key : Step × Bool) : M key ≤ rate := le_sup' M (mem_univ key)
  have hp (key : Step × Bool) : 0 < M key := zfi hr0 _ _
  have hrate0 : 0 < rate := (hp (0,false)).trans_le (hM _)
  have hrate1 : rate < 1 := (sup'_lt_iff univ_nonempty).mpr (fun key _ => hu1 key)
  refine ⟨rate,hrate0,hrate1,?_⟩
  intro t
  let S := piAntidiag (univ : Finset Step) t
  calc
    _ ≤ ∑ c ∈ S, ∑ key : Step × Bool,
          if 0 ≤ zao (zan r η key) c then ze r c else 0 := by
      change (∑ c ∈ S.filter (fun c => ¬zx r η c), ze r c) ≤ _
      rw [sum_filter]
      apply sum_le_sum
      intro c _
      by_cases hnear : zx r η c
      · rw [if_neg (not_not.mpr hnear)]
        apply sum_nonneg
        intro key _
        split <;> first | exact zt hr0.le c | exact le_rfl
      · rw [if_pos hnear]
        obtain ⟨key,hkey⟩ := zdh hnear
        have h := single_le_sum (s := (univ : Finset (Step × Bool)))
          (f := fun key => if 0 ≤ zao (zan r η key) c then ze r c else 0)
          (fun j _ => by split <;> first | exact zt hr0.le c | exact le_rfl)
          (mem_univ key)
        simpa only [if_pos hkey] using h
    _ = ∑ key : Step × Bool, ∑ c ∈ S.filter (fun c => 0 ≤ zao (zan r η key) c),
          ze r c := by simp only [sum_filter]; exact sum_comm
    _ ≤ ∑ key : Step × Bool, rate^t := by
      apply sum_le_sum
      intro key _
      apply le_trans (zep hr0.le (u key) _ (filter_subset _ _) (hu key).le ?_)
        (pow_le_pow_left₀ (hp key).le (hM key) _)
      intro c hc
      exact (mem_filter.mp hc).2
    _ = _ := by simp [Fintype.card_prod]

end
end KnightPaths

namespace KnightPaths

open Finset Filter

noncomputable section

def zq (u v : ℤ) : Step → ℤ := ![-(u+v),-(u+v),v,u]

def zn (u v : ℤ) : ℕ := ∑ i, (zq u v i).natAbs

theorem zey (u v : ℤ) : zn u v ≤ 3*(u.natAbs+v.natAbs) := by
  simp [zn,zq,Fin.sum_univ_four]
  have := Int.natAbs_add_le u v
  omega

theorem zdy (u v : ℤ) : zn (-u) (-v) = zn u v := by
  have h : -u + -v = -(u+v) := by ring
  simp [zn,zq,Fin.sum_univ_four,h]
  have h' : -v + -u = -(u+v) := by ring
  rw [h',Int.natAbs_neg]

def zr (u v : ℤ) (c : Step → ℕ) : Step → ℕ :=
  fun i => ((c i:ℤ)+zq u v i).toNat

theorem zah {u v : ℤ} {c : Step → ℕ} (i : Step)
    (h : 0 ≤ (c i:ℤ)+zq u v i) :
    (zr u v c i:ℤ)=(c i:ℤ)+zq u v i := Int.toNat_of_nonneg h

theorem zcf {u v : ℤ} {c : Step → ℕ}
    (h : ∀ i, 0 ≤ (c i:ℤ)+zq u v i) :
    zm (zr u v c) = zm c+(u,v) := by
  have he (i : Step) : zr u v c i • zw i = c i • zw i+zq u v i • zw i := by
    rw [← natCast_zsmul,zah i (h i),add_zsmul,natCast_zsmul]
  simp only [zm,he,sum_add_distrib]
  congr 1
  apply Prod.ext <;> simp [zq, zw, Fin.sum_univ_four] <;> ring

theorem zba {u v : ℤ} {c : Step → ℕ}
    (h : ∀ i, 0 ≤ (c i:ℤ)+zq u v i) :
    zp c (zr u v c) = zn u v := by
  unfold zp zn
  apply sum_congr rfl
  intro i _
  let d := zr u v c i
  have he : (d:ℤ)-(c i:ℤ)=zq u v i := by
    dsimp [d]
    rw [zah i (h i)]
    ring
  change (c i-d)+(d-c i) = _
  rw [← he]
  rcases le_total (c i) d with h' | h'
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h',Nat.sub_eq_zero_of_le h',zero_add]
  · rw [Int.natAbs_natCast_sub_natCast_of_le h',Nat.sub_eq_zero_of_le h',add_zero]

private theorem zdz {r η rate : ℝ} (hr0 : 0 ≤ r) (hrate0 : 0 < rate) (hrate1 : rate < 1)
    (hbad : ∀ t : ℕ,
      (∑ c ∈ (piAntidiag (univ : Finset Step) t).filter (fun c => ¬zx r η c), ze r c) ≤ 8*rate^t)
    {z : Point} {m : ℕ} (hm : (m:ℤ) ≤ level z) (hmlarge : 12 ≤ m) :
    (∑ c ∈ (zz (4*m) z).filter (fun c => ¬zx r η c), ze r c) ≤
      8*(((4*m:ℕ):ℝ)+1)*(rate^(1/4:ℝ))^m := by
  have hdisj : ((range (4*m+1)) : Set ℕ).PairwiseDisjoint (piAntidiag (univ : Finset Step)) := by
    intro t _ t' _ hne
    apply disjoint_left.mpr
    intro c hc hc'
    exact hne ((mem_piAntidiag.mp hc).1.symm.trans (mem_piAntidiag.mp hc').1)
  have hsum :
      (∑ c ∈ (zz (4*m) z).filter (fun c => ¬ zx r η c), ze r c) =
        ∑ t ∈ range (4*m+1),
          ∑ c ∈ (piAntidiag (univ : Finset Step) t).filter
            (fun c => zm c=z ∧ ¬zx r η c), ze r c := by
    rw [zz,filter_filter,zbb,filter_biUnion]
    rw [sum_biUnion]
    intro t ht t' ht' hne
    exact (hdisj ht ht' hne).mono (filter_subset _ _) (filter_subset _ _)
  rw [hsum]
  have htp (t : ℕ) (ht : m/3≤t) : rate^t ≤ (rate^(1/4:ℝ))^m := by
    rw [← Real.rpow_natCast rate,← Real.rpow_natCast (rate^(1/4:ℝ)),← Real.rpow_mul hrate0.le]
    apply Real.rpow_le_rpow_of_exponent_ge hrate0 hrate1.le
    have h : m ≤ 4*t := by omega
    have h' : (m:ℝ) ≤ 4*(t:ℝ) := by exact_mod_cast h
    linarith
  calc
    _ ≤ ∑ _ ∈ range (4*m+1), 8*(rate^(1/4:ℝ))^m := by
      apply sum_le_sum
      intro t _
      by_cases ht : m/3≤t
      · apply le_trans _ (mul_le_mul_of_nonneg_left (htp t ht) (by norm_num))
        apply le_trans _ (hbad t)
        apply sum_le_sum_of_subset_of_nonneg
        · intro c hc
          have h := mem_filter.mp hc
          exact mem_filter.mpr ⟨h.1,h.2.2⟩
        · intro c _ _
          exact zt hr0 c
      · have hemp : ((piAntidiag (univ : Finset Step) t).filter
            (fun c => zm c=z ∧ ¬zx r η c)) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro c hc
          have he := (mem_filter.mp hc).2.1
          have hl : zb c=t := (mem_piAntidiag.mp (mem_filter.mp hc).1).1
          have hb := (zak c).2
          rw [he,hl] at hb
          omega
        rw [hemp,sum_empty]
        positivity
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem zdk {r A : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hA : 1 < A) :
    ∃ κ rate : ℝ, 0 < κ ∧ 0 < rate ∧ rate < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ (z : Point) (u v : ℤ),
        (m:ℤ) ≤ level z → level z ≤ 4*(m:ℤ) → level (z+(u,v)) ≤ 4*(m:ℤ) →
          (zn u v:ℝ) ≤ κ*(m:ℝ) →
        zh r z ≤ A^zn u v*zh r (z+(u,v)) + 8*(4*(m:ℝ)+1)*rate^m := by
  let η := min ((r^3)/4) ((A-1)*r^3/(8*A))
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηr : η ≤ r^3/4 := min_le_left _ _
  have hηA : η ≤ (A-1)*r^3/(8*A) := min_le_right _ _
  have hscale : 4*A*η ≤ (A-1)*r^3 := by
    have := (le_div_iff₀ (by positivity : 0 < 8*A)).mp hηA
    nlinarith [mul_nonneg (mul_nonneg hA0.le hη.le) (by norm_num : (0:ℝ) ≤ 4)]
  have hη1 : η ≤ 1 := by
    have := pow_le_one₀ hr0.le (by linarith : r ≤ 1) (n := 3)
    linarith
  obtain ⟨ρ,hρ0,hρ1,hbad⟩ := zeq hr0 hr (show 0 < η/4 by positivity)
  let rate := ρ^(1/4:ℝ)
  let κ := η/96
  refine ⟨κ,rate,by positivity,Real.rpow_pos_of_pos hρ0 _,Real.rpow_lt_one hρ0.le hρ1 (by norm_num),?_⟩
  have hnat : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (12:ℕ), hnat.eventually_ge_atTop (6/η)] with m hmlarge hm z u v hz hzup hzu hcost
  let T := 4*m
  let S := (zz T z).filter (zx r (η/4))
  let B := (zz T z).filter (fun c => ¬ zx r (η/4) c)
  let U := zz T (z+(u,v))
  have hpad : (level z).toNat ≤ T := by dsimp [T]; omega
  have hpad' : (level (z+(u,v))).toNat ≤ T := by dsimp [T]; omega
  have hbad' : (∑ c ∈ B, ze r c) ≤ 8*(4*(m:ℝ)+1)*rate^m := by
    simpa only [B,T,rate,Nat.cast_mul,Nat.cast_ofNat] using
      zdz hr0.le hρ0 hρ1 hbad hz hmlarge
  have hcentral (c : Step → ℕ) (hc : c∈S) :
      (∀ i, 0 ≤ (c i:ℤ)+zq u v i) ∧
      ze r c ≤ A^zn u v*ze r (zr u v c) := by
    have hNear := (mem_filter.mp hc).2
    have hEq := (mem_filter.mp (mem_filter.mp hc).1).2
    have hL := (zak c).2
    rw [hEq] at hL
    have hLr : (m:ℝ) ≤ 3*(zb c:ℝ) := by
      exact_mod_cast (show m ≤ 3*zb c by omega)
    have hcost' : (zn u v:ℝ) ≤ η/32*(zb c:ℝ) := by
      dsimp [κ] at hcost
      have := mul_le_mul_of_nonneg_right hLr hη.le
      linarith
    have hnon (i : Step) : 0 ≤ (c i:ℤ)+zq u v i := by
      have hi := (abs_le.mp (hNear i)).1
      have hp := (zap hr0 (by linarith) i).2.1
      have hL0 : (0:ℝ) ≤ zb c := Nat.cast_nonneg _
      have hnat : (zq u v i).natAbs ≤ zn u v :=
        single_le_sum (fun j _ => Nat.zero_le (zq u v j).natAbs) (mem_univ i)
      have habs : -((zq u v i).natAbs:ℤ) ≤ zq u v i := by
        have h := neg_le_abs (zq u v i)
        rw [Int.abs_eq_natAbs] at h
        omega
      have habs' : -((zq u v i).natAbs:ℝ) ≤ ((zq u v i):ℝ) := by exact_mod_cast habs
      have hnat' : ((zq u v i).natAbs:ℝ) ≤ zn u v := by exact_mod_cast hnat
      have hcr : 0 ≤ (c i:ℝ)+((zq u v i):ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hp hL0,mul_le_mul_of_nonneg_right hηr hL0]
      exact_mod_cast hcr
    refine ⟨hnon,?_⟩
    have hsize : 2 ≤ η*(zb c:ℝ) := by
      have H := (div_le_iff₀ hη).mp hm
      have := mul_le_mul_of_nonneg_right hLr hη.le
      linarith
    have hh := (zdl hr0 (by linarith) hA hη.le hη1 hscale hNear hsize
      (show (zp c (zr u v c):ℝ) ≤ _ by
        rwa [zba hnon])).2
    rwa [zba hnon] at hh
  have hinj : Set.InjOn (zr u v) (↑S : Set (Step → ℕ)) := by
    intro c hc d hd he
    funext i
    have h := congrArg (fun f : Step → ℕ => (f i:ℤ)) he
    rw [zah i ((hcentral c hc).1 i),
      zah i ((hcentral d hd).1 i)] at h
    omega
  have hsub : S.image (zr u v) ⊆ U := by
    intro d hd
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hd
    have he : zm (zr u v c)=z+(u,v) := by
      rw [zcf (hcentral c hc).1, (mem_filter.mp (mem_filter.mp hc).1).2]
    have ht := (zak (zr u v c)).1
    rw [he] at ht
    exact mem_filter.mpr ⟨zck.mpr (by dsimp [T]; omega),he⟩
  rw [zbw r _ T hpad, zbw r _ T hpad']
  calc
    _ = (∑ c ∈ S, ze r c)+(∑ c ∈ B, ze r c) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (∑ c ∈ S, A^zn u v*ze r (zr u v c))+
        8*(4*(m:ℝ)+1)*rate^m := add_le_add (sum_le_sum (fun c hc => (hcentral c hc).2)) hbad'
    _ ≤ _ := by
      rw [← mul_sum,← sum_image hinj]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => zt hr0.le c))
        (pow_nonneg hA0.le _)) le_rfl

end
end KnightPaths

namespace KnightPaths

open Filter Set
open scoped Topology

noncomputable section

theorem zaa {r q : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Tendsto (fun m : ℕ => 8*(4*(m:ℝ)+1)*q^m/zh r (zd m)) atTop (𝓝 0) := by
  let C : ℝ := 8*5*2^24*3^4
  have hpoly : Tendsto (fun m : ℕ => C*((m:ℝ)^5*q^m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one 5 (by rwa [abs_of_nonneg hq0])).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hpoly
  · filter_upwards [zbh hr0 hr1 hr] with m hm
    exact div_nonneg (by positivity) ((by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).le.trans hm)
  · filter_upwards [zbh hr0 hr1 hr,eventually_ge_atTop (1:ℕ)] with m hm hm1
    have hD : 0 < (2:ℝ)^24*(2*(m:ℝ)+1)^4 := by positivity
    have hG : 0 < zh r (zd m) := (by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).trans_le hm
    have hI : 1 / zh r (zd m) ≤ (2:ℝ)^24*(2*(m:ℝ)+1)^4 := by
      rw [div_le_iff₀ hG]
      simpa only [mul_comm] using (div_le_iff₀ hD).mp hm
    have hmr : 1 ≤ (m:ℝ) := by exact_mod_cast hm1
    calc
      _ = (8*(4*(m:ℝ)+1)*q^m)*(1/zh r (zd m)) := by ring
      _ ≤ (8*(5*(m:ℝ))*q^m)*((2:ℝ)^24*(3*(m:ℝ))^4) := by
        gcongr
        · linarith
        · exact hI.trans (by gcongr <;> linarith)
      _ = _ := by dsimp [C]; ring

private theorem zaw {r A : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hA : 1 < A) (u v : ℤ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ᶠ m : ℕ in atTop,
        zh r (zd m+(u,v)) ≤ A^zn u v*zh r (zd m)+8*(4*(m:ℝ)+1)*q^m ∧
        zh r (zd m) ≤ A^zn u v*zh r (zd m+(u,v))+8*(4*(m:ℝ)+1)*q^m := by
  obtain ⟨κ,q,hκ,hq0,hq1,h⟩ := zdk hr0 hr1 hr hA
  refine ⟨q,hq0,hq1,?_⟩
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h,hn.eventually_ge_atTop (zn u v/κ),eventually_ge_atTop (u+v).natAbs]
    with m hm hcost hsize
  have hcost' : (zn u v:ℝ) ≤ κ*(m:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hκ).mp hcost
  have hbounds : (m:ℤ) ≤ level (zd m+(u,v)) ∧ level (zd m+(u,v)) ≤ 4*(m:ℤ) := by
    change (m:ℤ) ≤ ((m:ℤ)+u)+((m:ℤ)+v) ∧ ((m:ℤ)+u)+((m:ℤ)+v) ≤ 4*(m:ℤ)
    omega
  have hsimple : (m:ℤ) ≤ level (zd m) ∧ level (zd m) ≤ 4*(m:ℤ) := by
    change (m:ℤ) ≤ (m:ℤ)+m ∧ (m:ℤ)+m ≤ 4*(m:ℤ)
    omega
  have he : zd m+(u,v)+(-u,-v) = zd m := by
    ext <;> simp
  refine ⟨?_,hm _ u v hsimple.1 hsimple.2 hbounds.2 hcost'⟩
  have htarget : level (zd m+(u,v)+(-u,-v)) ≤ 4*(m:ℤ) := by rw [he]; exact hsimple.2
  have hcost'' : (zn (-u) (-v):ℝ) ≤ κ*(m:ℝ) := by rwa [zdy]
  have h' := hm (zd m+(u,v)) (-u) (-v) hbounds.1 hbounds.2 htarget hcost''
  simpa only [he,zdy] using h'

theorem zcs {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (u v : ℤ) :
    Tendsto (fun m : ℕ => zh r (zd m+(u,v))/zh r (zd m)) atTop (𝓝 1) := by
  have hG : ∀ᶠ m : ℕ in atTop, 0 < zh r (zd m) :=
    (zbh hr0 hr1 hr).mono fun m hm => (by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).trans_le hm
  have hA (B : ℝ) (hB : 1 < B) : ∃ A : ℝ, 1 < A ∧ A^zn u v < B := by
    have hc : Continuous (fun A : ℝ => A^zn u v) := continuous_id.pow _
    have h' : ContinuousWithinAt (fun A : ℝ => A^zn u v) (Ioi (1:ℝ)) 1 :=
      hc.continuousAt.continuousWithinAt
    have ht : Tendsto (fun A : ℝ => A^zn u v) (𝓝[>] (1:ℝ)) (𝓝 1) := by
      simpa only [ContinuousWithinAt,one_pow] using h'
    have hm : ∀ᶠ A : ℝ in 𝓝[>] (1:ℝ), 1<A := self_mem_nhdsWithin
    exact (hm.and (ht.eventually_lt_const hB)).exists
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    let B := (1+max b 0)/2
    have hB0 : 0 < B := by dsimp [B]; linarith [le_max_right b 0]
    have hB1 : B < 1 := by dsimp [B]; linarith [max_lt hb (zero_lt_one : (0:ℝ)<1)]
    obtain ⟨A,hA1,hAB⟩ := hA (1/B) ((one_lt_div hB0).2 hB1)
    have hmargin : 0 < 1-A^zn u v*B := by
      have hh := (lt_div_iff₀ hB0).mp hAB
      linarith
    obtain ⟨q,hq0,hq1,ht⟩ := zaw hr0 hr1 hr hA1 u v
    filter_upwards [hG,ht,(zaa hr0 hr1 hr hq0.le hq1).eventually_lt_const hmargin] with m hm ht' he
    have hineq : 1 ≤ A^zn u v*(zh r (zd m+(u,v))/zh r (zd m))+
        8*(4*(m:ℝ)+1)*q^m/zh r (zd m) := by
      rw [← mul_div_assoc,← add_div,le_div_iff₀ hm,one_mul]
      exact ht'.2
    have hpos : 0 < A^zn u v := pow_pos (by linarith) _
    have hlt : B < zh r (zd m+(u,v))/zh r (zd m) := by
      by_contra! hh
      linarith [mul_le_mul_of_nonneg_left hh hpos.le]
    exact (by dsimp [B]; linarith [le_max_left b 0] : b < B).trans hlt
  · intro b hb
    obtain ⟨A,hA1,hAb⟩ := hA b hb
    have hmargin : 0 < b-A^zn u v := sub_pos.mpr hAb
    obtain ⟨q,hq0,hq1,ht⟩ := zaw hr0 hr1 hr hA1 u v
    filter_upwards [hG,ht,(zaa hr0 hr1 hr hq0.le hq1).eventually_lt_const hmargin] with m hm ht' he
    have hineq : zh r (zd m+(u,v))/zh r (zd m) ≤
        A^zn u v+8*(4*(m:ℝ)+1)*q^m/zh r (zd m) := by
      rw [div_le_iff₀ hm,add_mul,div_mul_cancel₀ _ hm.ne']
      exact ht'.1
    linarith

end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def zl {t : ℕ} (word : Word t) : Word t := word ∘ Fin.rev

theorem zcz {t : ℕ} (word : Word t) : zl (zl word)=word := by
  funext i
  simp [zl]

theorem zbq {t : ℕ} (word : Word t) : zc (zl word) = zc word := by
  unfold zc
  exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)

theorem zdj {t : ℕ} (r : ℝ) (word : Word t) : zk r (zl word)=zk r word := by
  unfold zk
  exact Fintype.prod_equiv Fin.revPerm _ _ (fun i => rfl)

theorem zau {a b : ℕ} (u : Word a) (v : Word b) :
    zc (Fin.append u v) = zc u+zc v := by
  simp only [zc,Fin.sum_univ_add,Fin.append_left,Fin.append_right]

theorem zfq {a b : ℕ} (r : ℝ) (u : Word a) (v : Word b) :
    zk r (Fin.append u v) = zk r u*zk r v := by
  simp only [zk,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

theorem zcq {a b : ℕ} (u : Word a) (v : Word b) :
    zs (Fin.append u v) a (by omega) = u := by
  funext i
  change Fin.append u v (Fin.castAdd b i)=u i
  exact Fin.append_left u v i

theorem zcx {t : ℕ} (word : Word t) {a b : ℕ} (ha : a≤b) (hb : b≤t) :
    zs (zs word b hb) a ha = zs word a (ha.trans hb) := rfl

def zfd {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) : Word k :=
  fun i => word ⟨t-k+i.val,by omega⟩

theorem zel {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) :
    zs (zl word) k hk = zl (zfd word k hk) := by
  funext i
  simp only [zs,zl,zfd,Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

private theorem zfc {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) :
    Fin.append (zs word (t-k) (Nat.sub_le ..)) (zfd word k hk) =
      word ∘ Fin.cast (Nat.sub_add_cancel hk) := by
  funext i
  refine Fin.addCases (m := t-k) (n := k) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    rfl
  · intro j
    rw [Fin.append_right]
    rfl

theorem zbn {t : ℕ} (word : Word t) (k : ℕ) (hk : k≤t) :
    zc (zs (zl word) k hk) =
      zc word-zc (zs word (t-k) (Nat.sub_le ..)) := by
  rw [zel,zbq,eq_sub_iff_add_eq,add_comm,← zau,zfc]
  unfold zc
  exact Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hk)) _ _ (fun _ => rfl)

theorem zfy {a b : ℕ} (u : Word a) (v : Word b) :
    zfd (Fin.append u v) b (by omega)=v := by
  funext i
  have h : (⟨a+b-b+i.val,by omega⟩ : Fin (a+b)) = Fin.natAdd a i := by
    apply Fin.ext
    simp
  unfold zfd
  rw [h,Fin.append_right]

theorem zds {a b : ℕ} (u : Word a) (v : Word b) :
    zs (zl (Fin.append u v)) b (by omega) = zl v := by
  rw [zel,zfy]

def zae (z : Point) : Prop := 0 ≤ z.1 ∧ 0 ≤ z.2

instance (z : Point) : Decidable (zae z) := by unfold zae; infer_instance

def zi {t : ℕ} (word : Word t) : Prop :=
  ∀ k : Fin (t+1), zae (zc (zs word k.val (by omega)))

instance {t : ℕ} (word : Word t) : Decidable (zi word) := by unfold zi; infer_instance

theorem zbm {t m : ℕ} {word : Word t} (he : zc word=zd m) :
    zdp m word ↔ zi word ∧ zi (zl word) := by
  constructor
  · intro h
    refine ⟨fun k => ⟨(h k).1,(h k).2.1⟩,?_⟩
    intro k
    rw [zbn,he]
    have hc := h ⟨t-k.val,by omega⟩
    exact ⟨sub_nonneg.mpr hc.2.2.1,sub_nonneg.mpr hc.2.2.2⟩
  · rintro ⟨h₁,h₂⟩ k
    have hs := h₂ ⟨t-k.val,by omega⟩
    rw [zbn,he] at hs
    have hk : t-(t-k.val)=k.val := by omega
    simp only [zae] at hs
    obtain ⟨hX,hY⟩ := hs
    simp only [zd,Prod.fst_sub,Prod.snd_sub] at hX hY
    have hTake (a b : ℕ) (h : a=b) (ha : a≤t) (hb : b≤t) :
        zc (zs word a ha)=zc (zs word b hb) := by subst b; rfl
    rw [hTake _ _ hk (by omega) (by omega)] at hX hY
    exact ⟨(h₁ k).1,(h₁ k).2,sub_nonneg.mp hX,sub_nonneg.mp hY⟩

theorem zcc {t : ℕ} (word : Word t) :
    (zc word).1.natAbs ≤ 2*t ∧ (zc word).2.natAbs ≤ 2*t := by
  have hstep (i : Step) : |(zw i).1|≤2 ∧ |(zw i).2|≤2 := by
    fin_cases i <;> decide
  constructor
  · have h : |(zc word).1|≤2*(t:ℤ) := by
      simp only [zc,Prod.fst_sum]
      calc
        _ ≤ ∑ i, |(zw (word i)).1| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin t, (2:ℤ) := sum_le_sum (fun i _ => (hstep (word i)).1)
        _ = _ := by simp [mul_comm]
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  · have h : |(zc word).2|≤2*(t:ℤ) := by
      simp only [zc,Prod.snd_sum]
      calc
        _ ≤ ∑ i, |(zw (word i)).2| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin t, (2:ℤ) := sum_le_sum (fun i _ => (hstep (word i)).2)
        _ = _ := by simp [mul_comm]
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

def zf (r : ℝ) {t : ℕ} (P : Word t → Prop) : ℝ := by
  classical
  exact ∑ word, if P word then zk r word else 0

theorem zfr {r : ℝ} (hr : 2*r+2*r^3=1) (t : ℕ) :
    zf r (fun _ : Word t => True)=1 := by simp [zf,zej hr]

theorem wordMass_nonneg {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (P : Word t → Prop) :
    0 ≤ zf r P := by
  unfold zf
  apply sum_nonneg
  intro w _
  split
  · exact zj hr w
  · exact le_rfl

theorem zdv {r : ℝ} (hr : 0 ≤ r) {t : ℕ} {P Q : Word t → Prop}
    (hle : ∀ w, P w → Q w) : zf r P ≤ zf r Q := by
  classical
  unfold zf
  apply sum_le_sum
  intro w _
  by_cases hp : P w
  · simp [hp,hle w hp]
  · simp only [if_neg hp]
    split
    · exact zj hr w
    · exact le_rfl

theorem zbi {r : ℝ} {t : ℕ} {P Q : Word t → Prop}
    (h : ∀ w, P w ↔ Q w) : zf r P = zf r Q := by
  unfold zf
  apply sum_congr rfl
  intro w _
  by_cases hp : P w
  · have hq := (h w).mp hp
    simp [hp,hq]
  · have hq : ¬Q w := fun hq => hp ((h w).mpr hq)
    simp [hp,hq]

theorem zbt (r : ℝ) {t : ℕ} (P : Word t → Prop) [DecidablePred P] :
    zf r P = ∑ w ∈ univ.filter P, zk r w := by
  unfold zf
  rw [sum_filter]
  apply sum_congr rfl
  intro w _
  split <;> simp_all

theorem zat (r : ℝ) {a b : ℕ} (P : Word (a+b) → Prop) :
    zf r P = ∑ u : Word a, ∑ v : Word b,
      if P (Fin.append u v) then zk r u*zk r v else 0 := by
  classical
  unfold zf
  have h := Fintype.sum_equiv (Fin.appendEquiv a b : Word a × Word b ≃ Word (a+b))
    (fun w => if P (Fin.append w.1 w.2) then zk r (Fin.append w.1 w.2) else 0)
    (fun w => if P w then zk r w else 0) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  simpa only [zfq] using h.symm

def zca (t : ℕ) : Word t ≃ Word t where
  toFun := zl
  invFun := zl
  left_inv := zcz
  right_inv := zcz

theorem zem (r : ℝ) {t : ℕ} (P : Word t → Prop) :
    zf r (fun w => P (zl w))=zf r P := by
  classical
  unfold zf
  apply Fintype.sum_equiv (zca t)
  intro w
  simp [zca,zdj]

def zg {t k : ℕ} (P : Word k → Prop) (w : Word t) : Prop :=
  if h : k≤t then P (zs w k h) else False

theorem zcb {a b : ℕ} (P : Word a → Prop) (u : Word a) (v : Word b) :
    zg P (Fin.append u v) ↔ P u := by
  rw [zg,dif_pos (show a≤a+b by omega),zcq]

theorem zdc (r : ℝ) (hr : 2*r+2*r^3=1) {k l : ℕ} (P : Word k → Prop) :
    zf r (fun w : Word (k+l) => zg P w) = zf r P := by
  classical
  rw [zat,zf]
  apply sum_congr rfl
  intro u _
  simp only [zcb]
  by_cases hu : P u
  · simp only [if_pos hu,← mul_sum,zej hr,mul_one]
  · simp [hu]

theorem zdn (r : ℝ) (z : Point) {k l : ℕ} (P : Word k → Prop) :
    zf r (fun w : Word (k+l) => zc w=z ∧ zg P w) =
      ∑ u : Word k, if P u then zk r u*zu r l (z-zc u) else 0 := by
  classical
  rw [zat]
  apply sum_congr rfl
  intro u _
  simp only [zcb,zau]
  by_cases hu : P u
  · simp only [hu,and_true,if_true,zu,mul_sum]
    apply sum_congr rfl
    intro v _
    have h : zc u+zc v=z ↔ zc v=z-zc u := by
      rw [eq_sub_iff_add_eq,add_comm]
    simp only [h]
    split <;> simp
  · simp [hu]

private theorem zeg {r : ℝ} (hr : 0 ≤ r) (z : Point) (N : ℕ) :
    (∑ l ∈ range N, zu r l z) ≤ zh r z := by
  by_cases h : N ≤ (level z).toNat+1
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun l _ _ => zet hr l z)
  · have hn : 0 < N := by omega
    rw [zbv z (N-1) (by omega),zy,Nat.sub_add_cancel (by omega)]

def zaq (r : ℝ) (z : Point) (N : ℕ) {k : ℕ} (P : Word k → Prop) : ℝ :=
  ∑ t ∈ range N, zf r (fun w : Word t => zc w=z ∧ zg P w)

theorem zcy {r : ℝ} (hr : 0 ≤ r) (z : Point) (N : ℕ) {k : ℕ}
    (P : Word k → Prop) :
    zaq r z N P ≤ ∑ u : Word k, if P u then zk r u*zh r (z-zc u) else 0 := by
  classical
  let F := fun t => zf r (fun w : Word t => zc w=z ∧ zg P w)
  change (∑ t ∈ range N, F t) ≤ _
  have hI : Ico k N ⊆ range N := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
  rw [← sum_subset hI (f:=F) (fun t ht ht' => by
    have hn : ¬k≤t := fun h => ht' (mem_Ico.mpr ⟨h,mem_range.mp ht⟩)
    simp [F,zf,zg,hn])]
  rw [sum_Ico_eq_sum_range]
  calc
    _ = ∑ l ∈ range (N-k), ∑ u : Word k,
        if P u then zk r u*zu r l (z-zc u) else 0 := by
      apply sum_congr rfl
      intro l _
      simpa only [F,add_comm l k] using zdn r z (l:=l) P
    _ = ∑ u : Word k, ∑ l ∈ range (N-k),
        if P u then zk r u*zu r l (z-zc u) else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      by_cases hu : P u
      · simp only [if_pos hu,← mul_sum]
        exact mul_le_mul_of_nonneg_left (zeg hr _ _) (zj hr u)
      · simp [hu]

end
end KnightPaths

namespace KnightPaths

open Finset Filter
open scoped Classical Topology

noncomputable section

def zam (i : Step) : ℝ := -(zw i).1
def zbl (i : Step) : ℝ := -(zw i).2

theorem zdg (r u : ℝ) : zaj r zbl u=zaj r zam u := by
  simp [zaj,zam,zbl,za,zbk,zw,Fin.sum_univ_succ]
  ring

theorem zcu {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) :
    ∃ θ ρ : ℝ, 0 < θ ∧ 0 < ρ ∧ ρ < 1 ∧
      zaj r zam θ=ρ ∧ zaj r zbl θ=ρ := by
  have hmean : ∑ i, za r i*zam i < 0 := by
    simp [zam,za,zbk,zw,Fin.sum_univ_succ]
    nlinarith [pow_pos hr0 3]
  obtain ⟨θ,hθ,hρ⟩ := zeb hr zam hmean
  exact ⟨θ,zaj r zam θ,hθ,zfi hr0 _ _,hρ,rfl,zdg r θ⟩

theorem zev {t : ℕ} (w : Word t) :
    zbj zam w = -((zc w).1:ℝ) := by
  simp [zbj,zam,zc,Prod.fst_sum]

theorem zex {t : ℕ} (w : Word t) :
    zbj zbl w = -((zc w).2:ℝ) := by
  simp [zbj,zbl,zc,Prod.snd_sum]

theorem zce {r : ℝ} (hr : 0 ≤ r) {t : ℕ} (P Q : Word t → Prop) :
    zf r (fun w => P w ∨ Q w) ≤ zf r P+zf r Q := by
  unfold zf
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hw := zj hr w
  by_cases hp : P w <;> by_cases hq : Q w <;> simp [hp,hq,hw]

theorem zed {r : ℝ} (hr : 0 ≤ r) {t : ℕ} {ι : Type*} [Fintype ι] (P : ι → Word t → Prop) :
    zf r (fun w => ∃ i, P i w) ≤ ∑ i, zf r (P i) := by
  unfold zf
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases he : ∃ i, P i w
  · obtain ⟨i,hi⟩ := he
    simp only [if_pos (show ∃ i, P i w from ⟨i,hi⟩)]
    calc
      _ = (if P i w then zk r w else 0) := by simp [hi]
      _ ≤ _ := single_le_sum (f:=fun j => if P j w then zk r w else 0)
        (fun j _ => by split <;> first | exact zj hr w | exact le_rfl) (mem_univ i)
  · simp only [if_neg he]
    apply sum_nonneg
    intro i _
    split <;> first | exact zj hr w | exact le_rfl

theorem zek {r θ ρ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ)
    (hX : zaj r zam θ=ρ) (hY : zaj r zbl θ=ρ)
    (j : ℕ) (L : ℤ) :
    zf r (fun w : Word j => ¬zae ((L,L)+zc w)) ≤ 2*Real.exp (-θ*(L:ℝ))*ρ^j := by
  let X := fun w : Word j => (zc w).1 < -L
  let Y := fun w : Word j => (zc w).2 < -L
  have he : zf r (fun w : Word j => ¬zae ((L,L)+zc w)) =
      zf r (fun w => X w ∨ Y w) := by
    apply zbi
    intro w
    change ¬(0 ≤ L+(zc w).1 ∧ 0 ≤ L+(zc w).2) ↔
      (zc w).1 < -L ∨ (zc w).2 < -L
    omega
  have hx : zf r X ≤ Real.exp (-θ*(L:ℝ))*ρ^j := by
    letI : DecidablePred X := Classical.decPred _
    rw [zbt,← hX]
    apply zbg hr hθ
    intro w hw
    rw [zev]
    have h' : (zc w).1 < -L := (mem_filter.mp hw).2
    exact_mod_cast (show L ≤ -(zc w).1 by omega)
  have hy : zf r Y ≤ Real.exp (-θ*(L:ℝ))*ρ^j := by
    letI : DecidablePred Y := Classical.decPred _
    rw [zbt,← hY]
    apply zbg hr hθ
    intro w hw
    rw [zex]
    have h' : (zc w).2 < -L := (mem_filter.mp hw).2
    exact_mod_cast (show L ≤ -(zc w).2 by omega)
  rw [he]
  linarith [zce hr X Y]

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

theorem zdf {k t : ℕ} {w : Word t} (h : zi w) :
    2*k≤t → zg (@zi k) w := by
  intro ht
  have hk : k≤t := by omega
  rw [zg,dif_pos hk]
  intro i
  rw [zcx w (by omega) hk]
  exact h ⟨i.val,by omega⟩

theorem zdb (r : ℝ) (z : Point) {k l : ℕ} (P : Word k → Prop) :
    zf r (fun w : Word (k+l+k) =>
      zc w=z ∧ zg P w ∧ zg P (zl w)) =
      ∑ u : Word k, ∑ v : Word k,
        if P u ∧ P v then zk r u*zk r v*zu r l (z-zc u-zc v) else 0 := by
  let Q (w : Word (k+l+k)) := zc w=z ∧ zg P w ∧ zg P (zl w)
  calc
    _ = ∑ h : Word (k+l), ∑ v : Word k,
        if Q (Fin.append h v) then zk r h*zk r v else 0 := by
      rw [zat]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro v _
      by_cases hv : Q (Fin.append h v) <;> simp_all [Q]
    _ = ∑ v : Word k, ∑ h : Word (k+l),
        if Q (Fin.append h v) then zk r h*zk r v else 0 := sum_comm
    _ = ∑ v : Word k, ∑ u : Word k,
        if P u ∧ P (zl v) then
          zk r u*zk r v*zu r l (z-zc u-zc v) else 0 := by
      apply sum_congr rfl
      intro v _
      have he : (∑ h : Word (k+l), (if Q (Fin.append h v) then zk r h else 0)*zk r v) =
          ∑ h : Word (k+l), if Q (Fin.append h v) then zk r h*zk r v else 0 := by
        apply sum_congr rfl
        intro h _
        split <;> simp_all
      have heu (u : Word k) (w : Word l) :
          Q (Fin.append (Fin.append u w) v) ↔
            zc w=z-zc u-zc v ∧ P u ∧ P (zl v) := by
        dsimp only [Q]
        rw [zg,dif_pos (by omega : k≤k+l+k), zg,dif_pos (by omega : k≤k+l+k),
          zds, ← zcx _ (by omega : k≤k+l) (by omega : k+l≤k+l+k),
          zcq, zcq,zau,zau]
        have hadd : zc u+zc w+zc v=z ↔ zc w=z-zc u-zc v := by
          rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq]
          simp only [add_assoc,add_comm,add_left_comm]
        rw [hadd]
      have hf := zat r (fun h : Word (k+l) => Q (Fin.append h v))
      have hfold : (∑ h : Word (k+l), if Q (Fin.append h v) then zk r h else 0) =
          zf r (fun h : Word (k+l) => Q (Fin.append h v)) := by
        unfold zf
        apply sum_congr rfl
        intro h _
        by_cases hc : Q (Fin.append h v) <;> simp [hc]
      rw [← he,← sum_mul,hfold,hf,sum_mul]
      apply sum_congr rfl
      intro u _
      rw [sum_mul]
      by_cases hp : P u ∧ P (zl v)
      · simp only [if_pos hp,heu,hp,and_true,zu,mul_sum]
        apply sum_congr rfl
        intro w _
        split
        · ring
        · simp
      · simp [heu,hp]
    _ = ∑ v : Word k, ∑ u : Word k,
        if P u ∧ P v then zk r u*zk r v*zu r l (z-zc u-zc v) else 0 := by
      apply Fintype.sum_equiv (zca k)
      intro v
      simp [zca,zdj,zbq]
    _ = _ := sum_comm

def zag (r : ℝ) (m k : ℕ) : ℝ :=
  ∑ t ∈ range (2*m+1), zf r (fun w : Word t =>
    zc w=zd m ∧ 2*k≤t ∧ zg (@zi k) w ∧
      zg (@zi k) (zl w))

theorem zfp (r : ℝ) {m k : ℕ} (hm : k ≤ m) :
    zag r m k =
      ∑ u : Word k, ∑ v : Word k, if zi u ∧ zi v then
        zk r u*zk r v*zh r (zd m-zc u-zc v) else 0 := by
  unfold zag
  let F := fun t => zf r (fun w : Word t =>
    zc w=zd m ∧ 2*k≤t ∧ zg (@zi k) w ∧
      zg (@zi k) (zl w))
  change (∑ t ∈ range (2*m+1), F t) = _
  have hI : Ico (2*k) (2*m+1) ⊆ range (2*m+1) := fun t ht => mem_range.mpr (mem_Ico.mp ht).2
  rw [← sum_subset hI (f := F) (fun t ht ht' => by
    have hn : ¬2*k≤t := fun h => ht' (mem_Ico.mpr ⟨h,mem_range.mp ht⟩)
    simp [F,zf,hn])]
  rw [sum_Ico_eq_sum_range]
  calc
    _ = ∑ l ∈ range (2*m+1-2*k), ∑ u : Word k, ∑ v : Word k,
        if zi u ∧ zi v then
          zk r u*zk r v*zu r l (zd m-zc u-zc v) else 0 := by
      apply sum_congr rfl
      intro l _
      have he : 2*k+l=k+l+k := by omega
      rw [he]
      simp only [F,show 2*k≤k+l+k by omega,true_and]
      rw [zdb r (zd m) (@zi k)]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      by_cases hq : zi u ∧ zi v <;> simp [hq]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      by_cases hp : zi u ∧ zi v
      · simp only [if_pos hp,← mul_sum]
        congr 1
        let z := zd m-zc u-zc v
        have hz : (level z).toNat ≤ 2*m-2*k := by
          have hu := (zad u).1
          have hv := (zad v).1
          have h' : level z = 2*(m:ℤ)-zab u-zab v := by
            dsimp only [z,level,zd,Prod.fst_sub,Prod.snd_sub]
            have hu' := zai (word:=u)
            have hv' := zai (word:=v)
            unfold level at hu' hv'
            linarith
          rw [h']
          omega
        rw [zbv z (2*m-2*k) hz,zy]
        congr 2
        omega
      · simp [hp]

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Classical Topology

noncomputable section

def zbz {t : ℕ} (z : Point) (w : Word t) : Prop :=
  ∀ i : Fin (t+1), zae (z+zc (zs w i.val (by omega)))

private theorem zeo {a b i : ℕ} (u : Word a) (v : Word b) (hi : i≤b) :
    zs (Fin.append u v) (a+i) (by omega) = Fin.append u (zs v i hi) := by
  funext j
  refine Fin.addCases (m:=a) (n:=i) ?_ ?_ j
  · intro k
    change Fin.append u v (Fin.castAdd b k) = Fin.append u (zs v i hi) (Fin.castAdd i k)
    simp only [Fin.append_left]
  · intro k
    change Fin.append u v (Fin.natAdd a ⟨k.val,by omega⟩) =
      Fin.append u (zs v i hi) (Fin.natAdd a k)
    simp only [Fin.append_right,zs]

theorem zeh {a b : ℕ} {u : Word a} {v : Word b}
    (hu : zi u) (hv : zbz (zc u) v) : zi (Fin.append u v) := by
  intro k
  by_cases hk : k.val ≤ a
  · rw [← zcx _ hk (by omega : a≤a+b),zcq]
    exact hu ⟨k.val,by omega⟩
  · let i := k.val-a
    have h : k.val=a+i := by dsimp [i]; omega
    have hi : i≤b := by dsimp [i]; omega
    have htake (j : ℕ) (hj : j≤a+b) (he : j=a+i) :
        zc (zs (Fin.append u v) j hj)=zc u+zc (zs v i hi) := by
      subst j
      rw [zeo u v hi,zau]
    have H := hv ⟨i,by omega⟩
    simpa only [htake k.val (by omega) h] using H

theorem zdo {r : ℝ} (hr : 2*r+2*r^3=1) {t : ℕ} (P : Word t → Prop) :
    zf r P+zf r (fun w => ¬P w)=1 := by
  rw [← zfr hr t]
  unfold zf
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : P w <;> simp [hw]

theorem zcr {r θ ρ : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) (hθ : 0 ≤ θ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ<1) (hX : zaj r zam θ=ρ) (hY : zaj r zbl θ=ρ)
    (t : ℕ) (L : ℤ) :
    zf r (fun w : Word t => ¬zbz (L,L) w) ≤ 2*Real.exp (-θ*(L:ℝ))/(1-ρ) := by
  unfold zbz
  rw [zbi (fun w => not_forall : ∀ w : Word t, (¬∀ i : Fin (t+1),
    zae ((L,L)+zc (zs w i.val (by omega)))) ↔ _)]
  refine (zed hr0 _).trans ?_
  have hgeom : (∑ i : Fin (t+1), ρ^i.val) ≤ 1/(1-ρ) := by
    rw [Fin.sum_univ_eq_sum_range,one_div,← tsum_geometric_of_lt_one hρ0 hρ1]
    exact (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum _ (fun i _ => pow_nonneg hρ0 _)
  calc
    _ ≤ ∑ i : Fin (t+1), 2*Real.exp (-θ*(L:ℝ))*ρ^i.val := by
      apply sum_le_sum
      intro i _
      let P (w : Word i.val) := ¬zae ((L,L)+zc w)
      have hh := zdc r hr (l:=t-i.val) P
      have he : i.val+(t-i.val)=t := by omega
      rw [he] at hh
      have hv : zf r (fun w : Word t => ¬zae ((L,L)+zc (zs w i.val (by omega)))) =
          zf r (fun w : Word t => zg P w) :=
        zbi (fun w => by rw [zg,dif_pos (by omega : i.val≤t)])
      rw [hv,hh]
      exact zek hr0 hθ hX hY i.val L
    _ ≤ _ := by
      rw [← mul_sum]
      have hh := mul_le_mul_of_nonneg_left hgeom
        (show 0 ≤ 2*Real.exp (-θ*(L:ℝ)) by positivity)
      simpa only [← mul_div_assoc,mul_one] using hh

def zal (r : ℝ) (t : ℕ) : ℝ := zf r (@zi t)

theorem zci {r : ℝ} (hr0 : 0 ≤ r) (hr : 2*r+2*r^3=1) : Antitone (zal r) := by
  intro a b hab
  let P := @zi a
  have hh := zdc r hr (l:=b-a) P
  rw [Nat.add_sub_of_le hab] at hh
  rw [zal,zal,← hh]
  refine zdv hr0 ?_
  intro w hw
  rw [zg,dif_pos hab]
  intro i
  rw [zcx]
  exact hw ⟨i.val,by omega⟩

theorem zcn {r : ℝ} (hr0 : 0 < r) (hr : 2*r+2*r^3=1) :
    ∃ Q : ℝ, 0 < Q ∧ Tendsto (zal r) atTop (𝓝 Q) := by
  obtain ⟨θ,ρ,hθ,hρ0,hρ1,hX,hY⟩ := zcu hr0 hr
  have ht : Tendsto (fun L : ℕ => 2*Real.exp (-θ*(L:ℝ))/(1-ρ)) atTop (𝓝 0) := by
    have hn : Tendsto (fun L : ℕ => (L:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have he := (Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hθ)).2 hn)).const_mul (2:ℝ)
    simpa only [mul_zero,zero_div,Function.comp_apply] using he.div_const (1-ρ)
  obtain ⟨L,hL⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).exists
  let u : Word L := fun _ => (2:Step)
  have he : zc u = ((L:ℤ),2*(L:ℤ)) := by
    ext <;> simp [zc,u,zw,nsmul_eq_mul,Prod.fst_sum,Prod.snd_sum] <;> ring
  have hu : zi u := by
    intro i
    simp [zae,zc,zs,u,zw,nsmul_eq_mul,Prod.fst_sum,Prod.snd_sum]
  have hmass (t : ℕ) : zk r u/2 ≤ zal r (L+t) := by
    rw [zal,zat]
    let W (a : Word L) (v : Word t) : ℝ :=
      @ite ℝ (zi (Fin.append a v)) (Classical.propDecidable _)
        (zk r a*zk r v) 0
    have hnon (a : Word L) (_ : a∈(univ : Finset (Word L))) :
        0 ≤ ∑ v : Word t, W a v := by
      apply sum_nonneg
      intro v _
      unfold W
      split
      · exact mul_nonneg (zj hr0.le _) (zj hr0.le _)
      · exact le_rfl
    change zk r u/2 ≤ ∑ a, ∑ v, W a v
    refine le_trans ?_ (single_le_sum hnon (mem_univ u))
    have htail : 1-(1/2:ℝ) ≤ zf r (fun w : Word t => zbz (L,L) w) := by
      have h := zcr hr0.le hr hθ.le hρ0.le hρ1 hX hY t (L:ℤ)
      simp only [Int.cast_natCast] at h
      linarith [h.trans hL.le,zdo hr (fun w : Word t => zbz (L,L) w)]
    calc
      _ ≤ zk r u*zf r (fun w : Word t => zbz (L,L) w) := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (zj hr0.le _)
        linarith
      _ ≤ _ := by
        rw [zf,mul_sum]
        apply sum_le_sum
        intro v _
        unfold W
        by_cases hv : zbz (L,L) v
        · have hsv : zbz (zc u) v := by
            intro i
            have h := hv i
            rw [he]
            change 0 ≤ (L:ℤ)+(zc (zs v i.val _)).1 ∧
              0 ≤ 2*(L:ℤ)+(zc (zs v i.val _)).2
            exact ⟨h.1,by have := h.2; change 0 ≤ (L:ℤ)+_ at this; omega⟩
          simp [hv,zeh hu hsv]
        · simp only [if_neg hv,mul_zero]
          split
          · exact mul_nonneg (zj hr0.le _) (zj hr0.le _)
          · exact le_rfl
  have hall (t : ℕ) : zk r u/2 ≤ zal r t :=
    (hmass t).trans (zci hr0.le hr (by omega))
  have hB : BddBelow (range (zal r)) := ⟨zk r u/2,by rintro _ ⟨t,rfl⟩; exact hall t⟩
  refine ⟨⨅ t, zal r t,?_ ,tendsto_atTop_ciInf (zci hr0.le hr) hB⟩
  have hpositive : 0 < zk r u/2 := by rw [zcp]; positivity
  exact hpositive.trans_le (le_ciInf hall)

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

def zar {j : ℕ} (w : Word j) : Prop := ¬zae (zc w)

theorem zbu (r : ℝ) (m : ℕ) : zv r m =
    ∑ t ∈ range (2*m+1), zf r (fun w : Word t => zc w=zd m ∧ zdp m w) := by
  unfold zv
  apply sum_congr rfl
  intro t _
  simp only [zbf,zbt]

theorem weight_of_cover {r : ℝ} (hr : 0 ≤ r) {t : ℕ} {P : Word t → Prop}
    {ι : Type*} (I : Finset ι) (Q : ι → Word t → Prop)
    (h : ∀ w, P w → ∃ i ∈ I, Q i w) :
    zf r P ≤ ∑ i ∈ I, zf r (Q i) := by
  unfold zf
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  by_cases hp : P w
  · obtain ⟨i,hi,hq⟩ := h w hp
    rw [if_pos hp]
    have hle := single_le_sum (f:=fun j => if Q j w then zk r w else 0)
      (fun _ _ => by split <;> first | exact zj hr w | exact le_rfl) hi
    simpa only [if_pos hq] using hle
  · rw [if_neg hp]
    apply sum_nonneg
    intro j _
    split <;> first | exact zj hr w | exact le_rfl

theorem zcw {r : ℝ} (hr : 0 ≤ r) {t : ℕ}
    (P Q : Word t → Prop) {ι : Type*} (I : Finset ι) (R : ι → Word t → Prop)
    (h : ∀ w, P w → Q w ∨ ∃ i ∈ I, R i w) :
    zf r P ≤ zf r Q+∑ i ∈ I, zf r (R i) := by
  unfold zf
  rw [sum_comm,← sum_add_distrib]
  apply sum_le_sum
  intro w _
  have hnon : 0 ≤ ∑ i ∈ I, if R i w then zk r w else 0 :=
    sum_nonneg (fun i _ => by split <;> first | exact zj hr w | exact le_rfl)
  by_cases hp : P w
  · rw [if_pos hp]
    rcases h w hp with hq | ⟨i,hi,hiw⟩
    · rw [if_pos hq]
      linarith
    · have hle := single_le_sum (f:=fun j => if R j w then zk r w else 0)
        (fun _ _ => by split <;> first | exact zj hr w | exact le_rfl) hi
      rw [if_pos hiw] at hle
      split
      · linarith [zj hr w]
      · linarith
  · rw [if_neg hp]
    split
    · exact add_nonneg (zj hr w) hnon
    · rwa [zero_add]

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Classical Topology

noncomputable section

theorem zac {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    ∀ᶠ m : ℕ in atTop, 0 < zh r (zd m) :=
  (zbh hr0 hr1 hr).mono fun m hm => (by positivity : 0 < 1/((2:ℝ)^24*(2*(m:ℝ)+1)^4)).trans_le hm

theorem zdu {r A : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (hA : 1 < A) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ (j : ℕ) (w : Word j),
        zh r (zd m-zc w) ≤
          (A^12)^j*zh r (zd m)+8*(4*(m:ℝ)+1)*q^m := by
  obtain ⟨κ,q,hκ,hq0,hq1,hwalk⟩ := zdk hr0 hr1 hr hA
  let δ := min κ 1
  let s := A^(-δ)
  have hδ0 : 0 < δ := lt_min hκ zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδκ : δ ≤ κ := min_le_left _ _
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hs0 : 0 < s := Real.rpow_pos_of_pos hA0 _
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg hA (neg_neg_of_pos hδ0)
  have hsmall := (zaa hr0 hr1 hr hs0.le hs1).eventually_lt_const (show (0:ℝ)<1 by norm_num)
  refine ⟨q,hq0,hq1,?_⟩
  filter_upwards [hwalk,hsmall,zac hr0 hr1 hr] with m hm ht hmG
  intro j w
  have hj : 0 ≤ (j:ℝ) := by positivity
  have hmr : 0 ≤ (m:ℝ) := by positivity
  have hA12 : A^(12*j) = (A^12)^j := pow_mul _ _ _
  let z := zd m-zc w
  by_cases hnear : 12*(j:ℝ)≤δ*(m:ℝ)
  · let u := (zc w).1
    let v := (zc w).2
    have hz : z+(u,v)=zd m := by
      have he : (u,v)=zc w := Prod.eta _
      rw [he]
      exact sub_add_cancel _ _
    have hjm : 3*j ≤ m := by
      have hx := hnear.trans (mul_le_mul_of_nonneg_right hδ1 hmr)
      norm_num only [one_mul] at hx
      have hy : (3:ℝ)*j ≤ m := by linarith
      exact_mod_cast hy
    have hze : level z = 2*(m:ℤ)-zab w := by
      dsimp only [z,level,zd,Prod.fst_sub,Prod.snd_sub]
      have h := zai (word:=w)
      unfold level at h
      linarith
    have hzlo : (m:ℤ) ≤ level z := by rw [hze]; have := (zad w).2; omega
    have hzhi : level z ≤ 4*(m:ℤ) := by rw [hze]; omega
    have hzhi' : level (z+(u,v)) ≤ 4*(m:ℤ) := by
      rw [hz]
      change (m:ℤ)+m ≤ 4*(m:ℤ)
      omega
    have hjabs := zcc w
    have h12 : zn u v ≤ 12*j := by
      apply (zey u v).trans
      dsimp [u,v]
      omega
    have h12' : (zn u v:ℝ) ≤ 12*(j:ℝ) := by exact_mod_cast h12
    have hcost := (h12'.trans hnear).trans (mul_le_mul_of_nonneg_right hδκ hmr)
    have H := hm z u v hzlo hzhi hzhi' hcost
    rw [hz] at H
    apply H.trans
    rw [← hA12]
    gcongr <;> exact hA.le
  · have hs : s^m < zh r (zd m) := by
      have hh := (div_lt_iff₀ hmG).mp ht
      refine lt_of_le_of_lt ?_ (by simpa only [one_mul] using hh)
      calc
        s^m = 1*(s^m) := by ring
        _ ≤ _ := by gcongr; nlinarith
    have hinv : s^m=(A^(δ*(m:ℝ)))⁻¹ := by
      dsimp [s]
      rw [← Real.rpow_natCast,← Real.rpow_mul hA0.le,neg_mul,Real.rpow_neg hA0.le]
    rw [hinv,inv_eq_one_div,div_lt_iff₀ (Real.rpow_pos_of_pos hA0 _)] at hs
    have hpow : A^(δ*(m:ℝ)) ≤ A^(12*j) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA.le
      push_cast
      linarith
    have hone : 1 ≤ (A^12)^j*zh r (zd m) := by
      rw [← hA12]
      calc
        1 ≤ zh r (zd m)*A^(δ*(m:ℝ)) := hs.le
        _ ≤ A^(12*j)*zh r (zd m) := by rw [mul_comm]; gcongr
    exact (zfe hr0.le hr _).trans (hone.trans (le_add_of_nonneg_right (by positivity)))

theorem zez {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s<1) (k n : ℕ) :
    (∑ j ∈ Ico k n, s^j) ≤ s^k/(1-s) := by
  rw [sum_Ico_eq_sum_range]
  simp only [pow_add,← mul_sum]
  have hle : (∑ j ∈ range (n-k), s^j) ≤ 1/(1-s) := by
    rw [one_div,← tsum_geometric_of_lt_one hs0 hs1]
    exact (summable_geometric_of_lt_one hs0 hs1).sum_le_tsum _ (fun j _ => pow_nonneg hs0 _)
  simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left hle (pow_nonneg hs0 k)

theorem zfs {r A θ ρ q : ℝ} (hr0 : 0 ≤ r) (hA : 1 < A)
    (hθ : 0 ≤ θ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ<1) (hq0 : 0 ≤ q)
    (hX : zaj r zam θ=ρ) (hY : zaj r zbl θ=ρ) (hsmall : ρ*A^12<1)
    {m : ℕ} (hG : 0 ≤ zh r (zd m))
    (hC : ∀ (j : ℕ) (w : Word j),
      zh r (zd m-zc w) ≤ (A^12)^j*zh r (zd m)+8*(4*(m:ℝ)+1)*q^m)
    (k : ℕ) :
    (∑ j ∈ Ico k (2*m+1), zaq r (zd m) (2*m+1) (@zar j)) ≤
      2*((ρ*A^12)^k/(1-ρ*A^12))*zh r (zd m) +
      (2/(1-ρ))*(8*(4*(m:ℝ)+1)*q^m) := by
  let G := zh r (zd m)
  let E := 8*(4*(m:ℝ)+1)*q^m
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hA0 : 0 < A := zero_lt_one.trans hA
  have hmass (j : ℕ) : zf r (@zar j) ≤ 2*ρ^j := by
    have hz : ((0,0):Point)=0 := rfl
    change zf r (fun w : Word j => ¬zae (zc w)) ≤ _
    simpa [zar,hz] using zek hr0 hθ hX hY j 0
  have hterm (j : ℕ) :
      zaq r (zd m) (2*m+1) (@zar j) ≤
        2*(ρ*A^12)^j*G+2*ρ^j*E := by
    refine (zcy hr0 _ _ _).trans ?_
    have hK : 0 ≤ (A^12)^j*G+E := by positivity
    calc
      _ ≤ (∑ w : Word j, if zar w then zk r w else 0)*((A^12)^j*G+E) := by
        rw [sum_mul]
        apply sum_le_sum
        intro w _
        by_cases hw : zar w
        · simp only [if_pos hw]
          exact mul_le_mul_of_nonneg_left (hC j w) (zj hr0 _)
        · simp [hw]
      _ = zf r (@zar j)*((A^12)^j*G+E) := by
        congr 1
      _ ≤ 2*ρ^j*((A^12)^j*G+E) := mul_le_mul_of_nonneg_right (hmass j) hK
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ ∑ j ∈ Ico k (2*m+1), (2*(ρ*A^12)^j*G+2*ρ^j*E) := sum_le_sum (fun j _ => hterm j)
    _ = 2*(∑ j ∈ Ico k (2*m+1), (ρ*A^12)^j)*G+2*(∑ j ∈ Ico k (2*m+1), ρ^j)*E := by
      rw [sum_add_distrib,<-sum_mul,<-mul_sum,<-sum_mul,<-mul_sum]
    _ ≤ _ := by
      have hl := zez (mul_nonneg hρ0 (pow_nonneg hA0.le _)) hsmall k (2*m+1)
      have hh := zez hρ0 hρ1 k (2*m+1)
      have hright : (∑ j ∈ Ico k (2*m+1), ρ^j) ≤ 1/(1-ρ) :=
        hh.trans (div_le_div_of_nonneg_right (pow_le_one₀ hρ0 hρ1.le) (by linarith))
      have hleft := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤2)) hG
      have hr' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hright (by norm_num : (0:ℝ)≤2)) hE
      rw [← mul_div_assoc,mul_one] at hr'
      exact add_le_add hleft hr'

end
end KnightPaths

namespace KnightPaths

open Finset
open scoped Classical

noncomputable section

private theorem zbe {k t : ℕ} {w : Word t} (hgood : zg (@zi k) w)
    (hbad : ¬zi w) :
    ∃ j, k ≤ j ∧ j ≤ t ∧ zg (@zar j) w := by
  classical
  have hk : k ≤ t := by
    by_contra! h
    simp [zg,show ¬k≤t by omega] at hgood
  obtain ⟨j,hj⟩ := not_forall.mp hbad
  have hjk : k ≤ j.val := by
    by_contra! hl
    rw [zg,dif_pos hk] at hgood
    have h := hgood ⟨j.val,by omega⟩
    rw [zcx] at h
    exact hj h
  exact ⟨j.val,hjk,by omega,by rw [zg,dif_pos (by omega : j.val≤t)]; exact hj⟩

theorem zeu {r : ℝ} (hr : 0 ≤ r) {m k : ℕ} (hm : 3*k ≤ m) :
    zv r m ≤ zag r m k := by
  rw [zbu,zag]
  apply sum_le_sum
  intro t _
  apply zdv hr
  rintro w ⟨hw,hb⟩
  have hLen : 2*k ≤ t := by
    have hh := zai (word:=w)
    rw [hw] at hh
    change (m:ℤ)+m=zab w at hh
    have := (zad w).2
    omega
  have hq := (zbm hw).mp hb
  exact ⟨hw,hLen,zdf hq.1 hLen,zdf hq.2 hLen⟩

theorem zbx {r : ℝ} (hr : 0 ≤ r) (m k : ℕ) :
    zag r m k ≤ zv r m +
      2*(∑ j ∈ Ico k (2*m+1), zaq r (zd m) (2*m+1) (@zar j)) := by
  rw [zbu,zag]
  let Q (t : ℕ) (w : Word t) := zc w=zd m ∧ zdp m w
  let P (t j : ℕ) (w : Word t) := zc w=zd m ∧ zg (@zar j) w
  let R (t j : ℕ) (w : Word t) := zc w=zd m ∧ zg (@zar j) (zl w)
  let I := Ico k (2*m+1)
  have hR (t j : ℕ) : zf r (R t j)=zf r (P t j) := by
    rw [← zem r (P t j)]
    apply zbi
    intro w
    simp [P,R,zbq]
  have hBound (t : ℕ) (ht : t∈range (2*m+1)) :
      zf r (fun w : Word t => zc w=zd m ∧ 2*k≤t ∧ zg (@zi k) w ∧
        zg (@zi k) (zl w)) ≤
      zf r (Q t)+∑ j ∈ I, (zf r (P t j)+zf r (R t j)) := by
    refine (zcw hr _ (Q t) I (fun j w => P t j w ∨ R t j w) ?_).trans ?_
    · rintro w ⟨he,_,hF,hR⟩
      by_cases hq : zdp m w
      · exact Or.inl ⟨he,hq⟩
      · right
        have h := mt (zbm he).mpr hq
        rcases not_and_or.mp h with hbad | hbad
        · obtain ⟨j,hj,hjt,hP⟩ := zbe hF hbad
          exact ⟨j,mem_Ico.mpr ⟨hj,lt_of_le_of_lt hjt (mem_range.mp ht)⟩,Or.inl ⟨he,hP⟩⟩
        · obtain ⟨j,hj,hjt,hP⟩ := zbe hR hbad
          exact ⟨j,mem_Ico.mpr ⟨hj,lt_of_le_of_lt hjt (mem_range.mp ht)⟩,Or.inr ⟨he,hP⟩⟩
    · exact add_le_add le_rfl (sum_le_sum (fun j _ => zce hr (P t j) (R t j)))
  calc
    _ ≤ ∑ t ∈ range (2*m+1),
        (zf r (Q t)+∑ j ∈ I, (zf r (P t j)+zf r (R t j))) :=
      sum_le_sum hBound
    _ = _ := by
      simp only [hR,← two_mul,sum_add_distrib]
      rw [sum_comm (s:=range (2*m+1)) (t:=I)]
      simp only [← mul_sum]
      rfl

end
end KnightPaths

namespace KnightPaths

open Finset Filter Set
open scoped Classical Topology

noncomputable section

theorem zde {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) (k : ℕ) :
    Tendsto (fun m : ℕ => zag r m k/zh r (zd m))
      atTop (𝓝 (zal r k^2)) := by
  let f (u : Word k) := if zi u then zk r u else 0
  let G (m : ℕ) := zh r (zd m)
  let F (m : ℕ) := ∑ u : Word k, ∑ v : Word k,
    f u*f v*(zh r (zd m-zc u-zc v)/G m)
  have he : (fun m => zag r m k/G m) =ᶠ[atTop] F := by
    filter_upwards [eventually_ge_atTop k] with m hm
    rw [zfp r hm,sum_div]
    unfold F
    apply sum_congr rfl
    intro u _
    rw [sum_div]
    apply sum_congr rfl
    intro v _
    by_cases hu : zi u <;> by_cases hv : zi v <;> simp [hu,hv,f,mul_div_assoc]
  have hsum : zal r k = ∑ u, f u := by
    unfold zal zf
    apply sum_congr rfl
    intro u _
    by_cases h : zi u <;> simp [f,h]
  rw [hsum,sq,sum_mul]
  simp only [mul_sum]
  refine (tendsto_finsetSum univ (fun u _ => tendsto_finsetSum univ (fun v _ => ?_))).congr' he.symm
  have hz (m : ℕ) : zd m-zc u-zc v =
      zd m+(-(zc u).1-(zc v).1,-(zc u).2-(zc v).2) := by
    ext <;> simp <;> ring
  have hshift := zcs hr0 hr1 hr (-(zc u).1-(zc v).1) (-(zc u).2-(zc v).2)
  simpa only [hz,G,mul_one] using hshift.const_mul (f u*f v)

private theorem zfm {ρ : ℝ} (hρ : ρ<1) : ∃ A : ℝ, 1<A ∧ ρ*A^12<1 := by
  have hc : Continuous (fun A : ℝ => ρ*A^12) := (continuous_id.pow 12).const_mul ρ
  have hwithin : ContinuousWithinAt (fun A : ℝ => ρ*A^12) (Ioi (1:ℝ)) 1 :=
    hc.continuousAt.continuousWithinAt
  have ht : Tendsto (fun A : ℝ => ρ*A^12) (𝓝[>] (1:ℝ)) (𝓝 ρ) := by
    simpa only [ContinuousWithinAt,one_pow,mul_one] using hwithin
  have hmem : ∀ᶠ A : ℝ in 𝓝[>] (1:ℝ), 1<A := self_mem_nhdsWithin
  exact (hmem.and (ht.eventually_lt_const hρ)).exists

theorem zfg {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun m : ℕ => zv r m/zh r (zd m)) atTop (𝓝 c) := by
  obtain ⟨Q,hQ0,hQ⟩ := zcn hr0 hr
  obtain ⟨θ,ρ,hθ,hρ0,hρ1,hX,hY⟩ := zcu hr0 hr
  obtain ⟨A,hA,hAρ⟩ := zfm hρ1
  obtain ⟨q,hq0,hq1,hcont⟩ := zdu hr0 hr1 hr hA
  let H := fun m => zv r m
  let G := fun m => zh r (zd m)
  let E := fun m : ℕ => 8*(4*(m:ℝ)+1)*q^m/G m
  let s := ρ*A^12
  let L := fun k : ℕ => 4*(s^k/(1-s))
  let C := 4/(1-ρ)
  have hs0 : 0 ≤ s := mul_nonneg hρ0.le (pow_nonneg (zero_lt_one.trans hA).le _)
  have hs1 : s < 1 := hAρ
  have hL : Tendsto L atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).div_const (1-s)).const_mul (4:ℝ)
    simpa only [zero_div,mul_zero] using h
  have hE : Tendsto (fun m => C*E m) atTop (𝓝 0) := by
    simpa only [mul_zero] using (zaa hr0 hr1 hr hq0.le hq1).const_mul C
  have hQ₂ : Tendsto (fun k => zal r k^2) atTop (𝓝 (Q^2)) := hQ.pow 2
  have hb (k : ℕ) : ∀ᶠ m : ℕ in atTop,
       zag r m k/G m-L k-C*E m ≤ H m/G m ∧ H m/G m ≤ zag r m k/G m := by
    filter_upwards [hcont,zac hr0 hr1 hr,eventually_ge_atTop (3*k)] with m hC hG hm
    refine ⟨?_,div_le_div_of_nonneg_right (zeu hr0.le hm) hG.le⟩
    have hD := zfs hr0.le hA hθ.le hρ0.le hρ1 hq0.le hX hY hAρ hG.le hC k
    have hW := (zbx hr0.le m k).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ)≤2)))
    have hdiv := div_le_div_of_nonneg_right hW hG.le
    have he : 8*(4*(m:ℝ)+1)*q^m = E m*G m := by
      unfold E
      exact (div_mul_cancel₀ _ hG.ne').symm
    have hrw :
        (zv r m+2*(2*(s^k/(1-s))*G m+
          (2/(1-ρ))*(8*(4*(m:ℝ)+1)*q^m)))/G m = H m/G m+L k+C*E m := by
      rw [he]
      have hh : 2*(2*(s^k/(1-s))*G m+(2/(1-ρ))*(E m*G m)) = (L k+C*E m)*G m := by
        dsimp only [L,C]
        ring
      rw [hh,add_div,mul_div_cancel_right₀ _ (show G m ≠ 0 from hG.ne'),add_assoc]
    change zag r m k/G m ≤
      (zv r m+2*(2*(s^k/(1-s))*G m+(2/(1-ρ))*(8*(4*(m:ℝ)+1)*q^m)))/G m at hdiv
    rw [hrw] at hdiv
    linarith
  refine ⟨Q^2,by positivity,tendsto_order.2 ⟨?_,?_⟩⟩
  · intro b hb'
    have hQL : Tendsto (fun k => zal r k^2-L k) atTop (𝓝 (Q^2)) := by
      simpa only [sub_zero] using hQ₂.sub hL
    obtain ⟨k,hk⟩ := (hQL.eventually_const_lt hb').exists
    have ht : Tendsto (fun m => zag r m k/G m-L k-C*E m) atTop
        (𝓝 (zal r k^2-L k)) := by
      simpa only [sub_zero] using ((zde hr0 hr1 hr k).sub_const (L k)).sub hE
    filter_upwards [ht.eventually_const_lt hk,hb k] with m hm hg
    exact hm.trans_le hg.1
  · intro b hb'
    obtain ⟨k,hk⟩ := (hQ₂.eventually_lt_const hb').exists
    filter_upwards [(zde hr0 hr1 hr k).eventually_lt_const hk,hb k] with m hm hg
    exact hg.2.trans_lt hm

theorem zer {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1/2) (hr : 2*r+2*r^3=1) :
    Tendsto (fun m : ℕ => (count (m+1):ℝ)/count m) atTop (𝓝 (r^2)⁻¹) := by
  obtain ⟨c,hc,hT⟩ := zfg hr0 hr1 hr
  let H := fun m => zv r m
  let G := fun m => zh r (zd m)
  let R := fun m => H m/G m
  have hG : ∀ᶠ m : ℕ in atTop, 0 < G m := zac hr0 hr1 hr
  have hGs : ∀ᶠ m : ℕ in atTop, 0 < G (m+1) := (tendsto_add_atTop_nat 1).eventually hG
  have hH : ∀ᶠ m : ℕ in atTop, 0 < H m := by
    filter_upwards [hG,hT.eventually_const_lt hc] with m hm hTm
    exact (div_pos_iff_of_pos_right hm).mp hTm
  have hs := zcs hr0 hr1 hr 1 1
  have hd (m : ℕ) : zd m+(1,1)=zd (m+1) := by ext <;> simp [zd]
  have hS : Tendsto (fun m => G (m+1)/G m) atTop (𝓝 1) := by simpa only [G,hd] using hs
  have hRs : Tendsto (fun m => R (m+1)) atTop (𝓝 c) := hT.comp (tendsto_add_atTop_nat 1)
  have hR : Tendsto R atTop (𝓝 c) := hT
  have hlim : Tendsto (fun m => (r^2)⁻¹*((R (m+1)/R m)*(G (m+1)/G m))) atTop (𝓝 (r^2)⁻¹) := by
    simpa only [Pi.div_apply,div_self hc.ne',one_mul,mul_one] using ((hRs.div hR hc.ne').mul hS).const_mul (r^2)⁻¹
  refine hlim.congr' ?_
  filter_upwards [hG,hGs,hH] with m hGm hGsm hHm
  have ht : (R (m+1)/R m)*(G (m+1)/G m)=H (m+1)/H m := by
    dsimp only [R]
    field_simp [hGm.ne',hGsm.ne',hHm.ne']
  rw [ht]
  have hcnt : (count m:ℝ) ≠ 0 := by
    intro h
    simp [H,zct,h] at hHm
  simp only [H,zct,show 2*(m+1)=2*m+2 by omega,pow_add]
  field_simp [hcnt,hr0.ne']

theorem zee :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      Tendsto (fun m : ℕ => (count (m+1):ℝ)/count m) atTop (𝓝 d) := by
  obtain ⟨r,hr0,hr1,hr⟩ := zfw
  exact ⟨(r^2)⁻¹,zfz hr0 hr,zer hr0 hr1 hr⟩


end
end KnightPaths

namespace KnightPaths

open Finset

noncomputable section

def zby (z : Point) : Prop :=
  (z.1.natAbs=1 ∧ z.2.natAbs=2) ∨ (z.1.natAbs=2 ∧ z.2.natAbs=1)

theorem zco (z : Point) :
    (zby z ∧ 0 < level z) ↔ ∃ i : Step, zw i=z := by
  constructor
  · rcases z with ⟨x,y⟩
    simp only [zby,level]
    rintro ⟨h,hl⟩
    have hx (k : ℕ) (h : x.natAbs=k) : x = k ∨ x = -(k:ℤ) := by omega
    have hy (k : ℕ) (h : y.natAbs=k) : y = k ∨ y = -(k:ℤ) := by omega
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · rcases hx 1 h1 with (hx' | hx') <;> rcases hy 2 h2 with (hy' | hy')
      · exact ⟨2,by simpa [hx',hy',zw]⟩
      · omega
      · exact ⟨0,by simpa [hx',hy',zw]⟩
      · omega
    · rcases hx 2 h1 with (hx' | hx') <;> rcases hy 1 h2 with (hy' | hy')
      · exact ⟨3,by simpa [hx',hy',zw]⟩
      · exact ⟨1,by simpa [hx',hy',zw]⟩
      · omega
      · omega
  · rintro ⟨i,rfl⟩
    fin_cases i <;> norm_num [zby,zw,level]

def zcm (m : ℕ) (z : Point) : ℤ := |(m:ℤ)-z.1|+|(m:ℤ)-z.2|

theorem zch {m : ℕ} {z : Point} (h : zdm m z) :
    zcm m z = 2*(m:ℤ)-level z := by
  unfold zdm at h
  rw [zcm,abs_of_nonneg (sub_nonneg.mpr h.2.2.1),
    abs_of_nonneg (sub_nonneg.mpr h.2.2.2),level]
  ring

theorem exact_step_model {m : ℕ} {z w : Point} (hz : zdm m z) (hw : zdm m w) :
    (zby (w-z) ∧ zcm m w < zcm m z) ↔ ∃ i : Step, zw i=w-z := by
  rw [zch hw,zch hz,← zco]
  have he : level (w-z) = level w-level z := by simp [level]; ring
  rw [he]
  constructor
  · rintro ⟨hK,hle⟩
    exact ⟨hK,by omega⟩
  · rintro ⟨hK,hle⟩
    exact ⟨hK,by omega⟩

private theorem zcd {x : ℝ} (hx : x^3-4*x^2-8*x-4=0) : 0 < x := by
  have he : x^3=4*(x+1)^2 := by nlinarith
  by_contra! h
  rcases eq_or_lt_of_le h with (h | h)
  · subst x
    norm_num at hx
  · have hcube : x^3 < 0 := by nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h.ne) h]
    nlinarith [sq_nonneg (x+1)]

private theorem zay {x : ℝ} (hx : x^3-4*x^2-8*x-4=0) :
    4/x+8/x^2+4/x^3=1 := by
  have hpos := zcd hx
  field_simp [hpos.ne']
  nlinarith

theorem zfu {x y : ℝ} (hx : x^3-4*x^2-8*x-4=0) (hy : y^3-4*y^2-8*y-4=0) : x=y := by
  have hcmp {a b : ℝ} (ha : 0 < a) (hab : a < b) : 4/b+8/b^2+4/b^3 < 4/a+8/a^2+4/a^3 := by
    have h1 := div_lt_div_of_pos_left (by norm_num : (0:ℝ)<4) ha hab
    have h2 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤8)
      (pow_pos ha 2) (pow_le_pow_left₀ ha.le hab.le 2)
    have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤4)
      (pow_pos ha 3) (pow_le_pow_left₀ ha.le hab.le 3)
    linarith
  rcases lt_trichotomy x y with h | h | h
  · linarith [hcmp (zcd hx) h,zay hx,zay hy]
  · exact h
  · linarith [hcmp (zcd hy) h,zay hx,zay hy]

end
end KnightPaths

namespace KnightPaths

open Filter
open scoped Topology

/-- The catalog indexing, with board side length `n` at positive indices. -/
def zfl (n : ℕ) : ℕ := count (n-1)

/-- Kotešovec's consecutive-term conjecture for Kuleshov's knight paths. -/
theorem zdt :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      (∀ x : ℝ, x^3-4*x^2-8*x-4=0 → x=d) ∧
      Tendsto (fun n : ℕ => (zfl (n+1):ℝ)/zfl n) atTop (𝓝 d) := by
  obtain ⟨d,hd,hlim⟩ := zee
  refine ⟨d,hd,fun x hx => zfu hx hd,?_⟩
  refine (hlim.comp (tendsto_sub_atTop_nat 1)).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  simp only [Function.comp_apply,zfl,Nat.add_sub_cancel,Nat.sub_add_cancel hn]

/-- The published sequence assigns zero to the board of side length zero. -/
def zbo (n : ℕ) : ℕ := if n = 0 then 0 else zfl n

/-- The limit for the sequence with the published value at index zero. -/
theorem published_a367558_ratio :
    ∃ d : ℝ, d^3-4*d^2-8*d-4=0 ∧
      (∀ x : ℝ, x^3-4*x^2-8*x-4=0 → x=d) ∧
      Tendsto (fun n : ℕ => (zbo (n+1):ℝ) / zbo n) atTop (𝓝 d) := by
  obtain ⟨d, hd, hUniq, hLimit⟩ := zdt
  refine ⟨d, hd, hUniq, hLimit.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp [zbo, hn.ne', Nat.succ_ne_zero]


end KnightPaths

theorem OMA.solution : type_of% @OMA.S_oeis_a367558.main := by
  exact KnightPaths.zdt
