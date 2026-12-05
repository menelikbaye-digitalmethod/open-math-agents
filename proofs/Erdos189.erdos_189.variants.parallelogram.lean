import FormalConjectures.ErdosProblems.«189»
import Mathlib

/-!
# Disproof of the prescribed-area parallelogram variant of Erdős 189

Using an affine-invariant mean on `ℝ`, a greedy finite-sampling Gram bound gives a lower bound
on smoothed row correlations, and an orthogonality argument rules out zero incidences at
bilinear shear shifts.
-/

open Filter Finset Affine EuclideanGeometry
open scoped Topology BigOperators Real

namespace E189
noncomputable section

private def Bd {X : Type*} (f : X → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C
private lemma bd_const {X : Type*} (a : ℝ) : Bd (fun _ : X => a) := ⟨|a|, fun _ => le_rfl⟩
private lemma Bd.comp {X Y : Type*} {f : X → ℝ} (h : Bd f) (g : Y → X) : Bd (fun y => f (g y)) :=
  let ⟨C, hC⟩ := h; ⟨C, fun y => hC (g y)⟩
private lemma Bd.add {X : Type*} {f g : X → ℝ} (h : Bd f) (k : Bd g) : Bd (fun x => f x + g x) :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := k; ⟨a + b, fun x => (abs_add_le ..).trans (add_le_add (ha x) (hb x))⟩
private lemma Bd.mul {X : Type*} {f g : X → ℝ} (h : Bd f) (k : Bd g) : Bd (fun x => f x * g x) :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := k
  ⟨a * b, fun x => by rw [abs_mul]; exact mul_le_mul (ha x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (ha x))⟩
private lemma Bd.sub {X : Type*} {f g : X → ℝ} (h : Bd f) (k : Bd g) : Bd (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using h.add ((bd_const (-1)).mul k)
private lemma bd_sum {X I : Type*} (s : Finset I) (f : I → X → ℝ) (h : ∀ i ∈ s, Bd (f i)) :
    Bd (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bd_const (X := X) 0
  | insert i s hi ih => simpa [hi] using (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))
private lemma bound01 {X : Type*} {f : X → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : Bd f :=
  ⟨1, fun x => by rw [abs_of_nonneg (hf x).1]; exact (hf x).2⟩

private structure Av (X : Type*) where
  eval : (X → ℝ) → ℝ
  const : ∀ a : ℝ, eval (fun _ => a) = a
  add : ∀ {f g}, Bd f → Bd g → eval (fun x => f x + g x) = eval f + eval g
  smul : ∀ (a : ℝ) {f}, Bd f → eval (fun x => a * f x) = a * eval f
  mono : ∀ {f g}, Bd f → Bd g → (∀ x, f x ≤ g x) → eval f ≤ eval g

private instance {X : Type*} : CoeFun (Av X) (fun _ => (X → ℝ) → ℝ) := ⟨Av.eval⟩

private lemma Av.bound {X : Type*} (m : Av X) {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C) : |m f| ≤ C :=
  abs_le.mpr ⟨by simpa [m.const] using m.mono (bd_const (-C)) ⟨_, hf⟩ fun x => (abs_le.mp (hf x)).1,
    by simpa [m.const] using m.mono ⟨_, hf⟩ (bd_const C) fun x => (abs_le.mp (hf x)).2⟩

private lemma Av.nonneg {X : Type*} (m : Av X) {f : X → ℝ} (h : Bd f) (hf : ∀ x, 0 ≤ f x) : 0 ≤ m f :=
  m.const 0 ▸ m.mono (bd_const 0) h hf

private lemma Av.sub {X : Type*} (m : Av X) {f g : X → ℝ} (hf : Bd f) (hg : Bd g) :
    m (fun x => f x - g x) = m f - m g := by
  have hh := m.add hf ((bd_const (-1)).mul hg); rw [m.smul _ hg] at hh; simpa [sub_eq_add_neg] using hh

private lemma Av.sum {X I : Type*} (m : Av X) (s : Finset I) (f : I → X → ℝ) (hf : ∀ i ∈ s, Bd (f i)) :
    m (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m.const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [m.add (hf i (by simp)) (bd_sum s f fun j hj => hf j (by simp [hj])), ih fun j hj => hf j (by simp [hj])]

private lemma unit_av {Y : Type*} (z : Av Y) {f : Y → ℝ} (h : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    0 ≤ z f ∧ z f ≤ 1 :=
  ⟨z.nonneg (bound01 h) fun y => (h y).1, (z.mono (bound01 h) (bd_const 1) fun y => (h y).2).trans_eq (z.const 1)⟩

private lemma unit_mul {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : 0 ≤ a * b ∧ a * b ≤ 1 :=
  ⟨mul_nonneg ha.1 hb.1, by simpa using mul_le_mul ha.2 hb.2 hb.1 zero_le_one⟩

private def dirac {X : Type*} (x : X) : Av X :=
  ⟨fun f => f x, fun _ => rfl, fun _ _ => rfl, fun _ {_} _ => rfl, fun _ _ h => h x⟩

private def Av.map {X Y : Type*} (m : Av X) (t : X → Y) : Av Y :=
  ⟨fun f => m fun x => f (t x), m.const, fun h k => m.add (h.comp t) (k.comp t),
    fun a {_} h => m.smul a (h.comp t), fun h k e => m.mono (h.comp t) (k.comp t) fun x => e (t x)⟩

private def Av.bind {X Y : Type*} (m : Av X) (n : X → Av Y) : Av Y :=
  ⟨fun f => m fun x => n x f, fun a => by simp only [Av.const, m.const],
    fun {f g} hf hg => by
      simp only [(n _).add hf hg]
      exact m.add (let ⟨c, h⟩ := hf; ⟨c, fun x => (n x).bound h⟩) (let ⟨c, h⟩ := hg; ⟨c, fun x => (n x).bound h⟩),
    fun a {_} h => by simp only [(n _).smul a h]; exact m.smul a (let ⟨c, hc⟩ := h; ⟨c, fun x => (n x).bound hc⟩),
    fun h k e => m.mono (let ⟨c, hc⟩ := h; ⟨c, fun x => (n x).bound hc⟩)
      (let ⟨c, hc⟩ := k; ⟨c, fun x => (n x).bound hc⟩) fun x => (n x).mono h k e⟩

private def Av.prod {X Y : Type*} (m : Av X) (n : Av Y) : Av (X × Y) :=
  m.bind fun x => n.map fun y => (x, y)

private lemma ultraConv {X : Type*} (u : Ultrafilter X) {f : X → ℝ} (h : Bd f) :
    Tendsto f u (𝓝 (limUnder u f)) := by
  obtain ⟨C, hC⟩ := h
  refine tendsto_nhds_limUnder ?_
  obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (u.map f)
    (Filter.le_principal_iff.mpr (show ∀ᶠ x in (u : Filter X), f x ∈ Set.Icc (-C) C from
      Filter.Eventually.of_forall fun x => abs_le.mp (hC x)))
  exact ⟨x, hx⟩

private def ultraAv {X : Type*} (u : Ultrafilter X) : Av X :=
  ⟨fun f => limUnder u f, fun _ => tendsto_const_nhds.limUnder_eq,
    fun hf hg => ((ultraConv u hf).add (ultraConv u hg)).limUnder_eq,
    fun _ {_} hf => (tendsto_const_nhds.mul (ultraConv u hf)).limUnder_eq,
    fun hf hg h => le_of_tendsto_of_tendsto' (ultraConv u hf) (ultraConv u hg) h⟩

private def initial (n : ℕ) : Av ℕ :=
  ⟨fun f => (∑ j ∈ range (n + 1), f j) / (n + 1 : ℝ),
    fun _ => by simp; field_simp,
    fun _ _ => by simp [sum_add_distrib, add_div],
    fun _ {_} _ => by rw [← Finset.mul_sum]; ring,
    fun _ _ h => div_le_div_of_nonneg_right (sum_le_sum fun j _ => h j) (by positivity)⟩

private def natAv : Av ℕ := (ultraAv (Ultrafilter.of atTop)).bind initial

private lemma natAv_shift {f : ℕ → ℝ} (hf : Bd f) : natAv (fun j => f (j + 1)) = natAv f := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  let a n := initial n f; let b n := initial n fun j => f (j + 1)
  have ba : Bd a := let ⟨C, h⟩ := hf; ⟨C, fun n => (initial n).bound h⟩
  have bb : Bd b := let ⟨C, h⟩ := hf; ⟨C, fun n => (initial n).bound fun j => h (j + 1)⟩
  obtain ⟨C, hC⟩ := hf
  have ht : Tendsto (fun n => b n - a n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (C + C) / (n + 1 : ℝ)) (Eventually.of_forall fun n => ?_)
      (by simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat (C + C)).comp (tendsto_add_atTop_nat 1))
    have e : b n - a n = (f (n + 1) - f 0) / (n + 1 : ℝ) := by
      change _ / _ - _ / _ = _; rw [← sub_div]; congr 1
      have h := Finset.sum_range_succ' f (n + 1); rw [Finset.sum_range_succ] at h; linarith
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (n + 1 : ℝ))]
    gcongr; exact (abs_sub _ _).trans (add_le_add (hC _) (hC _))
  exact sub_eq_zero.mp (tendsto_nhds_unique ((ultraConv u bb).sub (ultraConv u ba)) (ht.mono_left (Ultrafilter.of_le atTop)))

private lemma comm_mean (G : Type*) [CommGroup G] :
    ∃ m : Av G, ∀ g (f : G → ℝ), Bd f → m (fun x => f (g * x)) = m f := by
  classical
  have hfin (s : Finset G) : ∃ m : Av G, ∀ g ∈ s, ∀ (f : G → ℝ), Bd f → m (fun x => f (g * x)) = m f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨dirac 1, by simp⟩
    | insert a s _ ih =>
      obtain ⟨m, hm⟩ := ih
      refine ⟨natAv.bind fun j => m.map fun x => a ^ j * x, fun g hg f hf => ?_⟩
      rcases Finset.mem_insert.mp hg with hga | hg
      · rw [hga]
        have hb : Bd (fun j : ℕ => m fun x => f (a ^ j * x)) := let ⟨C, h⟩ := hf; ⟨C, fun j => m.bound fun x => h _⟩
        change natAv (fun j : ℕ => m fun x => f (a * (a ^ j * x))) = natAv fun j : ℕ => m fun x => f (a ^ j * x)
        rw [← natAv_shift hb]; congr 1; funext j; congr 1; funext x; simp only [pow_succ]; ac_rfl
      · change natAv (fun j : ℕ => m fun x => f (g * (a ^ j * x))) = natAv fun j : ℕ => m fun x => f (a ^ j * x)
        congr 1; funext j; simpa only [mul_left_comm g] using hm g hg (fun x => f (a ^ j * x)) (hf.comp _)
  choose family hf using hfin
  refine ⟨(ultraAv (Ultrafilter.of atTop)).bind family, fun g f h => ?_⟩
  apply congrArg Filter.lim; apply Filter.map_congr; apply Ultrafilter.of_le atTop
  filter_upwards [eventually_ge_atTop ({g} : Finset G)] with s hs
  exact hf s g (hs (by simp)) f h

private structure AffAv extends Av ℝ where
  shift : ∀ (a : ℝ) {f}, Bd f → eval (fun x => f (x + a)) = eval f
  dil : ∀ {a : ℝ}, a ≠ 0 → ∀ {f}, Bd f → eval (fun x => f (a * x)) = eval f

private instance : CoeFun AffAv (fun _ => (ℝ → ℝ) → ℝ) := ⟨fun m => m.eval⟩

private lemma AffAv.affine (m : AffAv) {a : ℝ} (ha : a ≠ 0) (b : ℝ) {f : ℝ → ℝ} (h : Bd f) :
    m (fun x => f (a * x + b)) = m f := (m.dil ha (h.comp (· + b))).trans (m.shift b h)

private lemma aff_mean : Nonempty AffAv := by
  obtain ⟨m, hm⟩ := comm_mean (Multiplicative ℝ)
  obtain ⟨n, hn⟩ := comm_mean ℝˣ
  refine ⟨⟨n.bind fun (a : ℝˣ) => m.map fun x => (a : ℝ) * Multiplicative.toAdd x, ?_, ?_⟩⟩
  · intro b f h
    change n (fun a : ℝˣ => m fun x => f (↑a * Multiplicative.toAdd x + b)) =
      n (fun a : ℝˣ => m fun x => f (↑a * Multiplicative.toAdd x))
    congr 1; funext a
    rw [← hm (Multiplicative.ofAdd (b / (a : ℝ))) (fun x => f ((a : ℝ) * Multiplicative.toAdd x)) (h.comp _)]
    congr 1; funext x; change f _ = f ((a : ℝ) * (b / (a : ℝ) + Multiplicative.toAdd x)); congr 1; field_simp; ring
  · intro b hb f h
    have hg : Bd (fun a : ℝˣ => m fun x => f ((a : ℝ) * Multiplicative.toAdd x)) :=
      let ⟨C, hC⟩ := h; ⟨C, fun a => m.bound fun x => hC _⟩
    change n (fun a : ℝˣ => m fun x => f (b * (↑a * Multiplicative.toAdd x))) =
      n (fun a : ℝˣ => m fun x => f (↑a * Multiplicative.toAdd x))
    rw [← hn (Units.mk0 b hb) _ hg]; congr 1; funext a; congr 1; funext x
    change f (b * (_ * _)) = f ((b * _) * _); rw [mul_assoc]

private lemma no_linear_growth {b C : ℝ} (h : ∀ n : ℕ, (n : ℝ) * b ≤ C) : b ≤ 0 := by
  by_contra! hb; obtain ⟨n, hn⟩ := exists_nat_gt (C / b); exact not_lt_of_ge (h n) ((div_lt_iff₀ hb).mp hn)

private lemma gram_mean_lower {X Y : Type*} (m : Av X) (z : Av Y)
    (f : X → Y → ℝ) (hf : ∀ a y, 0 ≤ f a y ∧ f a y ≤ 1) :
    (m fun a => z (f a)) ^ 2 ≤ m fun a => m fun b => z fun y => f a y * f b y := by
  let d := m fun a => z (f a)
  let g a y := f a y - d
  have h1 a := bound01 (hf a)
  have hg a : Bd (g a) := (h1 a).sub (bd_const d)
  have hg' a y : |g a y| ≤ 1 + |d| := (abs_sub _ _).trans
    (add_le_add (by rw [abs_of_nonneg (hf a y).1]; exact (hf a y).2) le_rfl)
  let K a b := z fun y => g a y * g b y
  let C := (1 + |d|) * (1 + |d|)
  have hKb a b : |K a b| ≤ C := z.bound fun y => by
    rw [abs_mul]; exact mul_le_mul (hg' _ _) (hg' _ _) (abs_nonneg _) (by positivity)
  have hKpos (n : ℕ) (v : Fin n → X) : 0 ≤ ∑ i, ∑ j, K (v i) (v j) := by
    have B := bd_sum univ (fun i => g (v i)) fun i _ => hg _
    have t := z.nonneg (B.mul B) fun y => mul_self_nonneg _
    simp_rw [Finset.sum_mul, Finset.mul_sum] at t
    rw [z.sum univ _ fun i _ => bd_sum univ _ fun j _ => (hg _).mul (hg _)] at t
    simpa only [z.sum univ _ fun j _ => (hg _).mul (hg _)] using t
  have hsym a b : K a b = K b a := by simp only [K, mul_comm]
  let V := m fun a => m (K a)
  have hV : 0 ≤ V := by
    have hstep (n : ℕ) : 0 ≤ (n : ℝ) * (C + 1) + (n : ℝ) * ((n : ℝ) - 1) * V := by
      have hind : ∀ k ≤ n, ∃ v : Fin k → X,
          (∑ i, ∑ j, K (v i) (v j)) + 2 * ((n - k : ℕ) : ℝ) * (∑ i, m (K (v i))) ≤
            (k : ℝ) * (C + 1) + (k : ℝ) * (2 * (n : ℝ) - k - 1) * V := fun k hk => by
        induction k with
        | zero => exact ⟨Fin.elim0, by simp⟩
        | succ k ih =>
          obtain ⟨v, hv⟩ := ih (by omega)
          let r := n - k - 1
          let h (x : X) := 2 * (∑ i : Fin k, K (v i) x) + 2 * (r : ℝ) * m (K x)
          have hKb' : Bd (fun x => m (K x)) := ⟨C, fun x => m.bound (hKb x)⟩
          have hb1 : Bd (fun x => ∑ i : Fin k, K (v i) x) := bd_sum univ _ fun i _ => ⟨C, hKb _⟩
          have hbh : Bd h := ((bd_const 2).mul hb1).add ((bd_const (2 * (r : ℝ))).mul hKb')
          have hmh : m h = 2 * (∑ i : Fin k, m (K (v i))) + 2 * (r : ℝ) * V := by
            dsimp [h]; rw [m.add ((bd_const 2).mul hb1) ((bd_const _).mul hKb'), m.smul 2 hb1,
              m.smul (2 * (r : ℝ)) hKb', m.sum univ _ fun i _ => ⟨C, hKb _⟩]
          have hex : ∃ x, h x ≤ m h + 1 := by
            by_contra! hall
            have := m.mono (bd_const (m h + 1)) hbh fun x => (hall x).le
            rw [m.const] at this; linarith
          obtain ⟨x, hx⟩ := hex
          let v' : Fin (k + 1) → X := Fin.snoc (α := fun _ => X) v x
          refine ⟨v', ?_⟩
          have hsum1 : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), K (v' i) (v' j)) =
              (∑ i : Fin k, ∑ j : Fin k, K (v i) (v j)) + 2 * (∑ i : Fin k, K (v i) x) + K x x := by
            simp only [v', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib]
            have hsym' : (∑ i : Fin k, K x (v i)) = ∑ i : Fin k, K (v i) x := sum_congr rfl fun i _ => hsym x (v i)
            linarith
          have hsum2 : (∑ i : Fin (k + 1), m (K (v' i))) = (∑ i : Fin k, m (K (v i))) + m (K x) := by
            simp only [v', Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          have hKxx : K x x ≤ C := (le_abs_self _).trans (hKb x x)
          have hr1 : ((n - k : ℕ) : ℝ) = (r : ℝ) + 1 := by exact_mod_cast (by dsimp [r]; omega : n - k = r + 1)
          have hr2 : ((n - (k + 1) : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (by dsimp [r]; omega : n - (k + 1) = r)
          have hr3 : (r : ℝ) = (n : ℝ) - k - 1 := by
            rw [show (r : ℝ) = ((n - (k + 1) : ℕ) : ℝ) from hr2.symm, Nat.cast_sub hk]; push_cast; ring
          rw [hsum1, hsum2, hr2]; rw [hr1] at hv; rw [hmh] at hx; dsimp [h] at hx
          push_cast
          have hVeq : 2 * (r : ℝ) * V =
              ((k : ℝ) + 1) * (2 * (n : ℝ) - ((k : ℝ) + 1) - 1) * V - (k : ℝ) * (2 * (n : ℝ) - (k : ℝ) - 1) * V := by
            rw [hr3]; ring
          linarith [hv, hx, hKxx, hVeq]
      obtain ⟨v, hv⟩ := hind n le_rfl
      have h0 := hKpos n v
      simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hv
      nlinarith
    have hg' (n : ℕ) : (n : ℝ) * (-V) ≤ C + 1 := by
      have h := hstep (n + 1); push_cast at h
      have heq : ((n : ℝ) + 1) * (C + 1) + ((n : ℝ) + 1) * ((n : ℝ) + 1 - 1) * V =
        ((n : ℝ) + 1) * (C + 1 + (n : ℝ) * V) := by ring
      rw [heq] at h
      have h' := nonneg_of_mul_nonneg_right h (by positivity)
      linarith
    linarith [no_linear_growth hg']
  have dz : Bd (fun a => z (f a)) := ⟨1, fun a => z.bound fun y => by rw [abs_of_nonneg (hf a y).1]; exact (hf a y).2⟩
  have kc a b : |z fun y => f a y * f b y| ≤ 1 := z.bound fun y => by
    rw [abs_of_nonneg (mul_nonneg (hf _ _).1 (hf _ _).1)]
    exact (unit_mul (hf a y) (hf b y)).2
  have kg a b : K a b = z (fun y => f a y * f b y) - d * z (f a) - d * z (f b) + d * d := by
    change z (fun y => (f a y - d) * (f b y - d)) = _
    simp_rw [show ∀ x y : ℝ, (x - d) * (y - d) = x * y - d * x - d * y + d * d by intros; ring]
    rw [z.add ((((h1 a).mul (h1 b)).sub ((bd_const d).mul (h1 a))).sub ((bd_const d).mul (h1 b))) (bd_const _),
      z.sub (((h1 a).mul (h1 b)).sub ((bd_const d).mul (h1 a))) ((bd_const d).mul (h1 b)),
      z.sub ((h1 a).mul (h1 b)) ((bd_const d).mul (h1 a)), z.smul _ (h1 a), z.smul _ (h1 b), z.const]
  have krow a : m (K a) = m (fun b => z fun y => f a y * f b y) - d * z (f a) := by
    change m (fun b => K a b) = _; simp_rw [kg]
    have hb : Bd (fun b => z fun y => f a y * f b y) := ⟨1, kc a⟩
    rw [m.add ((hb.sub (bd_const _)).sub ((bd_const d).mul dz)) (bd_const _),
      m.sub (hb.sub (bd_const _)) ((bd_const d).mul dz), m.sub hb (bd_const _), m.smul _ dz, m.const, m.const]
    dsimp [d]; ring
  dsimp [V] at hV; simp_rw [krow] at hV
  rw [m.sub ⟨1, fun a => m.bound (kc a)⟩ ((bd_const d).mul dz), m.smul _ dz] at hV
  dsimp [d] at hV; linarith

private def atom (a x : ℝ) : ℝ := if x = a then 1 else 0
private lemma batom (a : ℝ) : Bd (atom a) := ⟨1, fun x => by unfold atom; split <;> norm_num⟩

private lemma atom_zero (m : AffAv) (a : ℝ) : m (atom a) = 0 := by
  have eq (b : ℝ) : m (atom b) = m (atom a) := by
    rw [← m.shift (a - b) (batom a)]; congr 1; funext x
    simp only [atom, show x + (a - b) = a ↔ x = b by constructor <;> intro h <;> linarith]
  have h (n : ℕ) : (n : ℝ) * m (atom a) ≤ 1 := by
    have H := m.toAv.mono (bd_sum univ (fun i : Fin n => atom (i : ℕ)) fun _ _ => batom _) (bd_const 1) fun x => by
      by_cases hx : ∃ i : Fin n, x = (i.val : ℝ)
      · obtain ⟨i, rfl⟩ := hx
        simp [atom, show ∀ j : Fin n, ((i.val : ℝ) = (j.val : ℝ)) ↔ i = j from
          fun j => ⟨fun he => Fin.ext (by exact_mod_cast he), fun e => by subst e; rfl⟩]
      · simp [atom, not_exists.mp hx]
    rw [m.toAv.const, m.toAv.sum _ _ fun _ _ => batom _] at H; simpa [eq] using H
  exact le_antisymm (no_linear_growth h) (m.toAv.nonneg (batom _) fun x => by unfold atom; split <;> norm_num)

private lemma abs_orth_bound {X : Type*} (z : Av X) {n : ℕ} (w : Fin n → X → ℝ) (v : X → ℝ)
    (hw : ∀ i x, |w i x| ≤ 1) (hv : ∀ x, |v x| ≤ 1)
    (ho : ∀ i j, i ≠ j → z (fun x => w i x * w j x) = 0)
    {d : ℝ} (hd : 0 < d) (hn : 0 < n) (hm : ∀ i, z (fun x => w i x * v x) ≤ -d) :
    (n : ℝ) * (d * d) ≤ 1 := by
  classical
  have bw i : Bd (w i) := ⟨1, hw i⟩; have bv : Bd v := ⟨1, hv⟩
  let S x := ∑ i, w i x; have bS : Bd S := bd_sum univ w fun i _ => bw i
  have h1 : z (fun x => S x * v x) ≤ -(n : ℝ) * d := by
    simp only [S, Finset.sum_mul, z.sum univ _ fun i _ => (bw i).mul bv]
    simpa using Finset.sum_le_sum (s := univ) fun i _ => hm i
  have h2 : z (fun x => S x * S x) ≤ (n : ℝ) := by
    simp only [S, Finset.sum_mul, Finset.mul_sum]
    rw [z.sum univ _ fun i _ => bd_sum univ _ fun j _ => (bw j).mul (bw i)]
    simp_rw [z.sum univ _ fun j _ => (bw j).mul (bw _)]
    calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) := by
          gcongr with i _ j _
          split_ifs with e
          · subst j; rw [← z.const 1]; refine z.mono ((bw i).mul (bw i)) (bd_const _) fun x => ?_
            have hx := abs_le.mp (hw i x); nlinarith
          · rw [ho j i (Ne.symm e)]
      _ = _ := by simp
  have hjens : z (fun x => S x * v x) * z (fun x => S x * v x) ≤ z (fun x => (S x * v x) * (S x * v x)) := by
    let c := z fun x => S x * v x; have bsv := bS.mul bv
    have H := z.nonneg ((bsv.sub (bd_const c)).mul (bsv.sub (bd_const c))) fun x => mul_self_nonneg _
    rw [show (fun x => (S x * v x - c) * (S x * v x - c)) = fun x => (S x * v x * (S x * v x) - (2 * c) * (S x * v x)) + c * c by
      funext; ring, z.add ((bsv.mul bsv).sub ((bd_const _).mul bsv)) (bd_const _),
      z.sub (bsv.mul bsv) ((bd_const _).mul bsv), z.smul _ bsv, z.const] at H
    dsimp [c] at H; linarith
  have htop := z.mono ((bS.mul bv).mul (bS.mul bv)) (bS.mul bS) fun x => by
    have xv := abs_le.mp (hv x); have h : v x * v x ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (mul_self_nonneg (S x)) (sub_nonneg.mpr h)]
  have nn : (0 : ℝ) < n := by exact_mod_cast hn
  have u := mul_self_le_mul_self (show 0 ≤ (n : ℝ) * d by positivity) (show (n : ℝ) * d ≤ -z fun x => S x * v x by linarith)
  exact (mul_le_mul_iff_right₀ nn).mp (by nlinarith)

private abbrev World := ℝ × ℝ × ℝ
private def pt (x y : ℝ) : ℝ² := WithLp.toLp 2 ![x, y]

private def pairObs {n : ℕ} (χ : ℝ² → Fin n) (i : Fin n) (r : ℝ) (w : World) : ℝ :=
  if r ≠ 0 ∧ χ (pt (w.2.1 + w.1 / r) (w.2.2 + 1 / r)) = i ∧ χ (pt (w.2.1 - w.1 / r) (w.2.2 - 1 / r)) = i
  then 1 else 0

private lemma pair01 {n : ℕ} (χ : ℝ² → Fin n) (i : Fin n) (r : ℝ) (w : World) :
    0 ≤ pairObs χ i r w ∧ pairObs χ i r w ≤ 1 := by unfold pairObs; split <;> norm_num

private lemma incidence (m : AffAv) (f : ℝ → World → ℝ) (h : ∀ r w, 0 ≤ f r w ∧ f r w ≤ 1)
    {c : ℝ} (hc : c ≠ 0) (avoid : ∀ r s (w : World), f r (w.1 + c * r * s, w.2) * f s w = 0) :
    m (fun r => (m.toAv.prod (m.toAv.prod m.toAv)) (f r)) ≤ 0 := by
  classical
  let z : Av World := m.toAv.prod (m.toAv.prod m.toAv)
  have hinvU (a : ℝ) {g : World → ℝ} (hg : Bd g) : z (fun w => g (w.1 + a, w.2)) = z g := by
    obtain ⟨C, hC⟩ := hg
    exact m.shift a (f := fun b => m fun x => m fun y => g (b, x, y))
      ⟨C, fun b => m.toAv.bound fun x => m.toAv.bound fun y => hC (b, x, y)⟩
  let corr r s t := z fun w => f r w * f s (w.1 + t, w.2)
  let smooth r s := m (corr r s)
  have ucorr r s t : 0 ≤ corr r s t ∧ corr r s t ≤ 1 := unit_av z fun _ => unit_mul (h _ _) (h _ _)
  have shifted r s a b : z (fun w => f r (w.1 + a, w.2) * f s (w.1 + b, w.2)) = corr r s (b - a) := by
    dsimp only [corr]; rw [← hinvU a ((bound01 (h r)).mul ((bound01 (h s)).comp _))]; congr 1; funext w
    rw [show w.1 + a + (b - a) = w.1 + b by ring]
  have hd2s : (m fun r => z (f r)) ^ 2 ≤ m fun r => m (smooth r) := by
    have H := gram_mean_lower (m.toAv.prod m.toAv) z (fun (p : ℝ × ℝ) (w : World) => f p.1 (w.1 + p.2, w.2)) fun _ _ => h _ _
    change (m fun r => m fun a => z fun w => f r (w.1 + a, w.2)) ^ 2 ≤
      m fun r => m fun a => m fun s => m fun b => z fun w => f r (w.1 + a, w.2) * f s (w.1 + b, w.2) at H
    simp only [hinvU _ (bound01 (h _)), m.toAv.const, shifted] at H
    have bshift r s a : m (fun b => corr r s (b - a)) = smooth r s := by
      simpa only [smooth, sub_eq_add_neg] using m.shift (-a) (bound01 (ucorr r s))
    simpa only [bshift, m.toAv.const] using H
  by_contra! hp
  let row r := m (smooth r)
  have row01 r : 0 ≤ row r ∧ row r ≤ 1 := unit_av m.toAv fun s => unit_av m.toAv (ucorr r s)
  have hrow : 0 < m row := lt_of_lt_of_le (sq_pos_of_pos hp) hd2s
  let d := m row / 2
  have hd : 0 < d := by dsimp [d]; positivity
  let good : Set ℝ := {r | r ≠ 0 ∧ d < row r}
  have hi : good.Infinite := fun hfin => by
    let s : Finset ℝ := insert 0 hfin.toFinset
    have hex : ∃ r ∉ s, d < row r := by
      by_contra! hh
      let spike x := ∑ a ∈ s, atom a x
      have hs : Bd spike := bd_sum s atom fun i _ => batom i
      have hz : m spike = 0 := by rw [m.toAv.sum s atom fun i _ => batom i]; simp [atom_zero m]
      have H := m.toAv.mono (bound01 row01) ((bd_const d).add hs) fun x => by
        by_cases hx : x ∈ s
        · have : spike x = 1 := by simp [spike, atom, hx]
          linarith [(row01 x).2]
        · have : spike x = 0 := by simp [spike, atom, hx]
          linarith [hh x hx]
      rw [m.toAv.add (bd_const _) hs, m.toAv.const, hz] at H; dsimp [d] at H; linarith
    obtain ⟨r, hr, hr'⟩ := hex
    have hh : r ≠ 0 ∧ r ∉ hfin.toFinset := by simpa [s] using hr
    exact hh.2 (hfin.mem_toFinset.mpr ⟨hh.1, hr'⟩)
  let ids := Set.Infinite.natEmbedding good hi
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (d * d))
  have hh := (div_lt_iff₀ (mul_pos hd hd)).mp hn
  have hn0 : 0 < n := by by_contra! hn'; rw [Nat.le_zero.mp hn'] at hh; norm_num at hh
  let P : Av (ℝ × ℝ × World) := m.toAv.prod (m.toAv.prod z)
  let Xr r (x : ℝ × ℝ × World) := f r (x.2.2.1 + c * r * x.1, x.2.2.2)
  let Yr r (x : ℝ × ℝ × World) := f r (x.2.2.1 + c * r * x.2.1, x.2.2.2)
  let Wr r (x : ℝ × ℝ × World) := Xr r x - Yr r x
  let vr (x : ℝ × ℝ × World) := f x.1 x.2.2
  have horth {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r ≠ s) : P (fun x => Wr r x * Wr s x) = 0 := by
    have bq := bound01 (ucorr r s)
    have br i : Bd (Xr i) := bound01 fun _ => h _ _
    have bs i : Bd (Yr i) := bound01 fun _ => h _ _
    have hcom : m (fun t => corr r s (c * s * t - c * r * t)) = smooth r s := by
      convert m.affine (mul_ne_zero hc (sub_ne_zero.mpr (Ne.symm hrs))) 0 bq using 1
      congr 1; funext t; congr 1; ring
    have xx : P (fun x => Xr r x * Xr s x) = smooth r s := by
      change m (fun t => m fun _ => z fun w => f r (w.1 + c * r * t, w.2) * f s (w.1 + c * s * t, w.2)) = _
      simpa only [m.toAv.const, shifted] using hcom
    have yy : P (fun x => Yr r x * Yr s x) = smooth r s := by
      change m (fun _ => m fun t => z fun w => f r (w.1 + c * r * t, w.2) * f s (w.1 + c * s * t, w.2)) = _
      simpa only [m.toAv.const, shifted] using hcom
    have xy : P (fun x => Xr r x * Yr s x) = smooth r s := by
      change m (fun t => m fun b => z fun w => f r (w.1 + c * r * t, w.2) * f s (w.1 + c * s * b, w.2)) = _
      simp only [shifted, sub_eq_add_neg]
      have inner t := m.affine (mul_ne_zero hc hs) (-(c * r * t)) bq
      simp only [inner, m.toAv.const]; rfl
    have yx : P (fun x => Yr r x * Xr s x) = smooth r s := by
      change m (fun t => m fun b => z fun w => f r (w.1 + c * r * b, w.2) * f s (w.1 + c * s * t, w.2)) = _
      simp only [shifted, show ∀ t b, c * s * t - c * r * b = -(c * r) * b + c * s * t by intros; ring]
      have inner t := m.affine (neg_ne_zero.mpr (mul_ne_zero hc hr)) (c * s * t) bq
      simp only [inner, m.toAv.const]; rfl
    change P (fun x => (Xr r x - Yr r x) * (Xr s x - Yr s x)) = 0
    simp_rw [show ∀ a b c d : ℝ, (a - b) * (c - d) = (a * c - a * d) - b * c + b * d by intros; ring]
    rw [P.add ((((br r).mul (br s)).sub ((br r).mul (bs s))).sub ((bs r).mul (br s))) ((bs r).mul (bs s)),
      P.sub (((br r).mul (br s)).sub ((br r).mul (bs s))) ((bs r).mul (br s)),
      P.sub ((br r).mul (br s)) ((br r).mul (bs s)), xx, xy, yx, yy]; ring
  have htest {r : ℝ} (hr : r ≠ 0) : P (fun x => Wr r x * vr x) = -row r := by
    have ba : Bd (Xr r) := bound01 fun _ => h _ _
    have bb : Bd (Yr r) := bound01 fun _ => h _ _
    have bv : Bd vr := bound01 fun _ => h _ _
    have xx : P (fun x => Xr r x * vr x) = 0 := by
      change m (fun t => m fun _ => z fun w => f r (w.1 + c * r * t, w.2) * f t w) = 0
      simp only [avoid, z.const, m.toAv.const]
    have yy : P (fun x => Yr r x * vr x) = row r := by
      change m (fun t => m fun b => z fun w => f r (w.1 + c * r * b, w.2) * f t w) = _
      congr 1; funext t
      have eq b := shifted r t (c * r * b) 0
      simp only [add_zero, zero_sub, ← neg_mul] at eq; simp_rw [eq]
      simpa [smooth] using m.affine (neg_ne_zero.mpr (mul_ne_zero hc hr)) 0 (bound01 (ucorr r t))
    change P (fun x => (Xr r x - Yr r x) * vr x) = _
    simp_rw [sub_mul]; rw [P.sub (ba.mul bv) (bb.mul bv), xx, yy, zero_sub]
  have H := abs_orth_bound P (fun i : Fin n => Wr (ids i.val).val) vr
    (fun i x => by
      have h1 := h (ids i.val).val (x.2.2.1 + c * (ids i.val).val * x.1, x.2.2.2)
      have h2 := h (ids i.val).val (x.2.2.1 + c * (ids i.val).val * x.2.1, x.2.2.2)
      exact abs_le.mpr ⟨by dsimp only [Wr, Xr, Yr]; linarith, by dsimp only [Wr, Xr, Yr]; linarith⟩)
    (fun x => by rw [abs_of_nonneg (h _ _).1]; exact (h _ _).2)
    (fun i j ne => horth (ids i).property.1 (ids j).property.1 fun e => ne (Fin.ext (ids.injective (Subtype.ext e))))
    hd hn0 (fun i => (htest (ids i).property.1).le.trans (neg_le_neg (ids i).property.2.le))
  linarith

private lemma area_coords (a b c : ℝ²) :
    dist a b * dist b c * (∡ a b c).sin = (a 0 - b 0) * (c 1 - b 1) - (a 1 - b 1) * (c 0 - b 0) := by
  let o : Orientation ℝ ℝ² (Fin 2) := Module.Oriented.positiveOrientation
  rw [dist_comm b c, dist_eq_norm, dist_eq_norm]
  change ‖a - b‖ * ‖c - b‖ * (o.oangle (a - b) (c - b)).sin = _
  rw [← o.norm_kahler, Orientation.oangle, Real.Angle.sin_coe, Complex.norm_mul_sin_arg]
  simp only [Orientation.kahler_apply_apply, Complex.add_im, Complex.ofReal_im, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero]
  rw [o.areaForm_to_volumeForm, o.volumeForm_robust (EuclideanSpace.basisFun (Fin 2) ℝ) rfl,
    Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr, mul_comm]

private lemma par_sub {a b c d : ℝ²} (h : a - b = -(c - d)) : line[ℝ, a, b] ∥ line[ℝ, c, d] := by
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair, vectorSpan_pair]
  change ℝ ∙ (a - b) = ℝ ∙ (c - d); rw [h]; simpa using Submodule.span_neg (R := ℝ) ({c - d} : Set ℝ²)

theorem positive : Erdos189.Erdos189For
    (fun a b c d ↦ line[ℝ, a, b] ∥ line[ℝ, c, d] ∧ line[ℝ, a, d] ∥ line[ℝ, b, c])
    (fun a b c _ ↦ dist a b * dist b c * (∡ a b c).sin) := by
  classical
  intro n _ χ; by_contra! no; choose A hA hno using no
  let m := Classical.choice aff_mean
  let z : Av World := m.toAv.prod (m.toAv.prod m.toAv)
  have zero i : m (fun r => z (pairObs χ i r)) ≤ 0 :=
    incidence m (pairObs χ i) (pair01 χ i) (c := -A i / 2) (by have := hA i; linarith) fun r s w => by
      rcases w with ⟨b, x, y⟩; unfold pairObs; split_ifs with h1 h2 <;> try norm_num
      exfalso; obtain ⟨hr, hp, hn⟩ := h1; obtain ⟨hs, hq, hm⟩ := h2
      let u := (b + -A i / 2 * r * s) / r; let v := 1 / r; let q := b / s; let t := 1 / s
      let a := pt (x + u) (y + v); let b' := pt (x + q) (y + t)
      let c := pt (x - u) (y - v); let d := pt (x - q) (y - t)
      have he : -2 * (u * t - v * q) = A i := by dsimp [u, v, q, t]; field_simp; ring
      have hsum : a + c = b' + d := by ext k; fin_cases k <;> simp [a, b', c, d, pt]
      have hcs {p q r : ℝ²} (hp : 0 < dist p q * dist q r * (∡ p q r).sin) : (∡ p q r).sign = 1 := by
        rw [Real.Angle.sign, sign_eq_one_iff]; by_contra! hh
        exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg dist_nonneg dist_nonneg) hh) hp
      refine hno i a b' c d (by simp only [Set.insert_subset_iff, Set.singleton_subset_iff,
          Set.mem_preimage, Set.mem_singleton_iff]; exact ⟨hp, hq, hn, hm⟩) ?_ ?_
        (par_sub (by linear_combination (norm := abel) hsum))
        (by
          have hh := par_sub (a := a) (b := d) (c := c) (d := b') (by linear_combination (norm := abel) hsum)
          simpa [Set.pair_comm c b'] using hh)
      · rw [isCcwConvexPolygon_four]
        have := hA i
        refine ⟨hcs ?_, hcs ?_, hcs ?_, hcs ?_⟩ <;> rw [area_coords] <;> simp [a, b', c, d, pt] <;> nlinarith
      · rw [area_coords]; simp [a, b', c, pt]; nlinarith
  let M := m.toAv.prod z
  let idx := Fin n × Fin (n + 1) × Fin (n + 1)
  let F (k : idx) (v : ℝ × World) :=
    pairObs χ k.1 (v.1 / (k.2.1.val - k.2.2.val))
      (v.2.1, v.2.2.1 + (k.2.1.val + k.2.2.val) * v.2.1 / v.1, v.2.2.2 + (k.2.1.val + k.2.2.val) / v.1)
  have non (k : idx) v : 0 ≤ F k v ∧ F k v ≤ 1 := pair01 ..
  have hup (k : idx) : M (F k) ≤ 0 := by
    change m (fun r => m fun b => m fun x => m fun y => F k (r, b, x, y)) ≤ 0
    have htr (r b : ℝ) : m (fun x => m fun y => F k (r, b, x, y)) =
        m (fun x => m fun y => pairObs χ k.1 (r / (k.2.1.val - k.2.2.val)) (b, x, y)) := by
      let f x y := pairObs χ k.1 (r / (k.2.1.val - k.2.2.val)) (b, x, y)
      let u := (k.2.1.val + k.2.2.val) * b / r; let v := (k.2.1.val + k.2.2.val) / r
      change m (fun x => m fun y => f (x + u) (y + v)) = m fun x => m (f x)
      have e x := m.shift v (f := f (x + u)) (bound01 fun y => pair01 ..)
      simp only [e]
      exact m.shift u (f := fun x => m (f x)) (bound01 fun x => unit_av m.toAv fun y => pair01 ..)
    simp_rw [htr]
    let f r := z (pairObs χ k.1 r)
    change m (fun r => f (r / (k.2.1.val - k.2.2.val))) ≤ 0
    by_cases eq : (k.2.1.val : ℝ) = k.2.2.val
    · rw [eq, sub_self]; simp only [div_zero]
      have h0 : f 0 = 0 := by
        change z (pairObs χ k.1 0) = 0
        rw [show pairObs χ k.1 0 = fun _ => 0 from by funext w; simp [pairObs], z.const]
      simp [h0, m.toAv.const]
    · have h := m.dil (inv_ne_zero (sub_ne_zero.mpr eq)) (f := f) (bound01 fun r => unit_av z (pair01 χ k.1 r))
      rw [show (fun r => f (r / (k.2.1.val - k.2.2.val))) = (fun r => f (((k.2.1.val : ℝ) - k.2.2.val)⁻¹ * r)) from by
        funext r; rw [div_eq_inv_mul], h]
      exact zero k.1
  have lower (v : ℝ × World) : 1 - atom 0 v.1 ≤ ∑ k, F k v := by
    rcases v with ⟨r, b, x, y⟩
    by_cases hr : r = 0
    · subst r; simpa [atom] using sum_nonneg (s := univ) fun k _ => (non k (0, b, x, y)).1
    · let col (j : Fin (n + 1)) := χ (pt (x + 2 * j.val * b / r) (y + 2 * j.val / r))
      obtain ⟨j, l, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt col (by simp)
      have hk : F (col j, j, l) (r, b, x, y) = 1 := by
        have hd : (j.val : ℝ) - l.val ≠ 0 := sub_ne_zero.mpr fun h => hne (Fin.ext (by exact_mod_cast h))
        dsimp only [F, pairObs]; rw [if_pos]; refine ⟨div_ne_zero hr hd, ?_, ?_⟩
        · change χ (pt _ _) = χ (pt _ _); congr 2 <;> field_simp <;> ring
        · rw [he]; change χ (pt _ _) = χ (pt _ _); congr 2 <;> field_simp <;> ring
      simpa [atom, hr, hk] using single_le_sum (f := fun k => F k (r, b, x, y)) (fun a _ => (non a _).1) (mem_univ (col j, j, l))
  have H := M.mono ((bd_const 1).sub ((batom 0).comp Prod.fst)) (bd_sum univ F fun k _ => bound01 (non k)) lower
  rw [M.sub (bd_const 1) ((batom 0).comp Prod.fst), M.const, M.sum _ _ fun k _ => bound01 (non k)] at H
  have sp : M (fun x : ℝ × World => atom 0 x.1) = 0 := by change m (fun r => z fun _ => atom 0 r) = 0; simp [z.const, atom_zero]
  have up : ∑ k, M (F k) ≤ 0 := sum_nonpos fun k _ => hup k
  linarith

end
end E189

theorem OMA.disproof : ¬ (type_of% @Erdos189.erdos_189.variants.parallelogram) :=
  fun h => h E189.positive
