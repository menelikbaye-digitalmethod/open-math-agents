import OMAStatements.S_oeis_a242105
import Mathlib

open Finset
namespace SquareBarrier

noncomputable def weight : ℕ → ℝ
  | 0 => 1
  | j+1 => 2 * (Real.sqrt (j+1 : ℕ) - Real.sqrt j)

lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  cases j with
  | zero => norm_num [weight]
  | succ j =>
    simp only [weight]
    have := Real.sqrt_le_sqrt (show (j : ℝ) ≤ (j+1 : ℕ) by exact_mod_cast Nat.le_succ j)
    linarith

lemma weight_lower (j k : ℕ) (hk : 0 < k) (hj : j ≤ k^2) :
    1 ≤ (k : ℝ) * weight j := by
  cases j with
  | zero => simpa [weight] using (show (1:ℝ) ≤ k by exact_mod_cast hk)
  | succ j =>
    have h₁ := Real.sq_sqrt (show (0:ℝ) ≤ (j+1:ℕ) by positivity)
    have h₂ := Real.sq_sqrt (show (0:ℝ) ≤ j by positivity)
    have hb : Real.sqrt (j+1 : ℕ) ≤ k := (Real.sqrt_le_iff).mpr ⟨by positivity, by exact_mod_cast hj⟩
    have ha := Real.sqrt_le_sqrt (show (j : ℝ) ≤ (j+1 : ℕ) by exact_mod_cast Nat.le_succ j)
    simp only [weight]
    push_cast at *
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ 2*(k:ℝ) - Real.sqrt (j+1) - Real.sqrt j by linarith)]

lemma sum_weight (m : ℕ) : ∑ j ∈ range (m+1), weight j = 1 + 2 * Real.sqrt m := by
  induction m with
  | zero => norm_num [weight]
  | succ m ih => rw [sum_range_succ, ih]; simp only [weight]; ring

def good (n : ℕ) := univ.filter (fun f : Fin n → Fin (n^2+1) =>
    (∀ i j : Fin n, i < j → f i < f j) ∧ ∀ k : Fin n, (f k : ℕ) ≤ ((k : ℕ)+1)^2)

private def reorder (n : ℕ) (x : ↥(good n) × Equiv.Perm (Fin n)) :
    Fin n → Fin (n^2+1) := x.1.val ∘ x.2

private lemma reorder_injective (n : ℕ) : Function.Injective (reorder n) := by
  rintro ⟨⟨f,hf⟩,σ⟩ ⟨⟨g,hg⟩,τ⟩ heq
  have fm : StrictMono f := fun i j h => (mem_filter.mp hf).2.1 i j h
  have gm : StrictMono g := fun i j h => (mem_filter.mp hg).2.1 i j h
  change f ∘ σ = g ∘ τ at heq
  have eqfg := congrArg Set.range heq
  rw [Set.range_comp, Set.range_comp, σ.surjective.range_eq, τ.surjective.range_eq,
    Set.image_univ, Set.image_univ] at eqfg
  obtain rfl := (fm.range_inj gm).mp eqfg
  have : σ = τ := Equiv.ext fun i => fm.injective (congrFun heq i)
  subst τ
  rfl

private lemma unit_mass {n : ℕ} (f : ↥(good n)) :
    1 ≤ (n.factorial : ℝ) * ∏ i, weight (f.val i) := by
  have h := Finset.prod_le_prod (s := (univ : Finset (Fin n)))
    (f := fun _ => (1:ℝ)) (g := fun (i : Fin n) => ((i:ℕ)+1:ℝ)*weight (f.val i))
    (fun _ _ => zero_le_one) (fun i _ => by
      simpa using weight_lower _ ((i:ℕ)+1) (by omega) ((mem_filter.mp f.prop).2.2 i))
  rw [prod_mul_distrib] at h
  have fac : ∏ i : Fin n, ((i:ℕ)+1:ℝ) = n.factorial := by
    rw [Fin.prod_univ_eq_prod_range (fun i => ((i:ℝ)+1))]
    exact_mod_cast prod_range_add_one_eq_factorial n
  simpa [fac] using h

theorem upper (n : ℕ) : ((good n).card : ℝ) ≤ (1+2*(n:ℝ))^n := by
  classical
  let W := fun f : Fin n → Fin (n^2+1) => ∏ i, weight (f i)
  have hw (f) : 0 ≤ W f := Finset.prod_nonneg (fun _ _ => weight_nonneg _)
  let E : ↥(good n) × Equiv.Perm (Fin n) ↪ (Fin n → Fin (n^2+1)) :=
    ⟨reorder n, reorder_injective n⟩
  have bound := sum_le_univ_sum_of_nonneg (s := univ.map E) (f := W) hw
  rw [sum_map, Fintype.sum_prod_type] at bound
  have hmass (f : ↥(good n)) : (1:ℝ) ≤ ∑ σ : Equiv.Perm (Fin n), W (E (f,σ)) := by
    have hw' (σ : Equiv.Perm (Fin n)) : W (E (f,σ)) = W f.val :=
      Equiv.prod_comp σ (fun i => weight (f.val i))
    simpa [hw', Fintype.card_perm, W] using unit_mass f
  have total := Fintype.prod_sum (fun (_ : Fin n) (j : Fin (n^2+1)) => weight j.val)
  have hsum : ∑ j : Fin (n^2+1), weight j.val = 1+2*(n:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range, sum_weight]
    simp
  calc
    ((good n).card : ℝ) = ∑ _ : ↥(good n), (1:ℝ) := by simp
    _ ≤ _ := (sum_le_sum fun f _ => hmass f).trans bound
    _ = _ := by simpa [W, hsum] using total.symm

end SquareBarrier

open Finset
namespace SquareBarrier

def bounded (n b : ℕ) := univ.filter (fun f : Fin n → Fin (b+1) =>
  (∀ i j, i < j → f i < f j) ∧ ∀ i, (f i : ℕ) ≤ ((i:ℕ)+1)^2)

private def selections (k b c : ℕ) := (Ioc b c).powersetCard k

private def pick {k b c : ℕ} (t : ↥(selections k b c)) :=
  t.val.orderEmbOfFin (mem_powersetCard.mp t.prop).2

private lemma pick_bounds {k b c : ℕ} (t : ↥(selections k b c)) (i : Fin k) :
    b < pick t i ∧ pick t i ≤ c :=
  mem_Ioc.mp ((mem_powersetCard.mp t.prop).1 (orderEmbOfFin_mem ..))

private def extend {n k b c : ℕ} (hbc : b ≤ c) (hc : c ≤ (n+1)^2)
    (p : ↥(bounded n b) × ↥(selections k b c)) : ↥(bounded (n+k) c) := by
  let left := fun i : Fin n => (p.1.val i).castLE (by omega : b+1 ≤ c+1)
  let right := fun j : Fin k => (⟨pick p.2 j, by have := (pick_bounds p.2 j).2; omega⟩ : Fin (c+1))
  refine ⟨Fin.append left right, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩⟩
  · intro i j
    cases i using Fin.addCases with
    | left i =>
      cases j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        intro hij
        exact (mem_filter.mp p.1.prop).2.1 i j hij
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        intro _
        exact lt_of_le_of_lt (α := ℕ) (Nat.le_of_lt_succ (p.1.val i).isLt) (pick_bounds p.2 j).1
    | right i =>
      cases j using Fin.addCases with
      | left j =>
        intro hij
        change n + i.val < j.val at hij
        omega
      | right j =>
        simp only [Fin.append_right]
        intro hij
        change n + i.val < n + j.val at hij
        exact (pick p.2).strictMono (show i < j from Nat.lt_of_add_lt_add_left hij)
  · intro i
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left, Fin.val_castAdd]
      exact (mem_filter.mp p.1.prop).2.2 i
    | right j =>
      simp only [Fin.append_right, Fin.val_natAdd]
      exact (pick_bounds p.2 j).2.trans (hc.trans (Nat.pow_le_pow_left (by omega) 2))

private lemma extend_inj {n k b c : ℕ} (hbc : b ≤ c) (hc : c ≤ (n+1)^2) :
    Function.Injective (extend (k:=k) hbc hc) := by
  rintro ⟨f,s⟩ ⟨g,t⟩ h
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply Fin.ext
    simpa [extend] using congrArg (fun q : ↥(bounded (n+k) c) => (q.val (i.castAdd k)).val) h
  · apply Subtype.ext
    have eqp : (pick s : Fin k → ℕ) = pick t := by
      funext j
      have e := congrArg (fun q : ↥(bounded (n+k) c) => (q.val (j.natAdd n)).val) h
      simpa [extend] using e
    have := congrArg Set.range eqp
    simpa [pick, range_orderEmbOfFin] using this

theorem block_step {n k b c : ℕ} (hbc : b ≤ c) (hc : c ≤ (n+1)^2) :
    (bounded n b).card * (c-b).choose k ≤ (bounded (n+k) c).card := by
  have := Fintype.card_le_of_injective _ (extend_inj (k:=k) hbc hc)
  rw [Fintype.card_prod] at this
  rw [Fintype.card_coe (bounded n b), Fintype.card_coe (selections k b c),
    Fintype.card_coe (bounded (n+k) c)] at this
  simpa [selections] using this

end SquareBarrier

namespace SquareBarrier
open Filter
open scoped Topology

def B (k n : ℕ) := (bounded n ((n-k)^2)).card

lemma b_pos (k n : ℕ) (hn : 2*k+2 ≤ n) : 0 < B k n := by
  apply card_pos.mpr
  have hcap : n ≤ (n-k)^2 := by
    have hk : k ≤ n := by omega
    have h2 : 2 ≤ n-k := by omega
    nlinarith only [Nat.sub_add_cancel hk, hn, Nat.mul_le_mul_left (n-k) h2]
  let f := fun i : Fin n => (⟨i.val, by omega⟩ : Fin ((n-k)^2+1))
  exact ⟨f, mem_filter.mpr ⟨mem_univ _, fun _ _ h => h, fun i => by dsimp [f]; nlinarith⟩⟩

lemma b_le (k n : ℕ) : B k n ≤ (bounded n (n^2)).card := by
  have hc : (n-k)^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
  let lift (f : ↥(bounded n ((n-k)^2))) : ↥(bounded n (n^2)) :=
    ⟨fun i => (f.val i).castLE (by omega), mem_filter.mpr ⟨mem_univ _, (mem_filter.mp f.prop).2⟩⟩
  have inj : Function.Injective lift := fun x y h => Subtype.ext <| funext fun i => Fin.ext <|
    congrArg (fun q : ↥(bounded n (n^2)) => (q.val i).val) h
  simpa [B] using Fintype.card_le_of_injective lift inj

lemma growth_step {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (hs : r * (k.factorial : ℝ)^((k:ℝ)⁻¹) < 2*k) :
    ∀ᶠ n : ℕ in atTop, (B k n : ℝ) * (r^k * ((n+k).factorial : ℝ)) ≤
      (B k (n+k) : ℝ) * (n.factorial : ℝ) := by
  let s := r * (k.factorial : ℝ)^((k:ℝ)⁻¹)
  have hspos : 0 ≤ s := by dsimp [s]; positivity
  have gap : 0 < 2*(k:ℝ)-s := sub_pos.mpr hs
  obtain ⟨M,hM⟩ := exists_nat_gt (((k:ℝ)^2+k+s*k)/(2*k-s))
  filter_upwards [eventually_ge_atTop (max k M)] with n hn
  have hnk : k ≤ n := le_trans (le_max_left ..) hn
  have hM' : (M:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right ..) hn
  have hnum := (div_lt_iff₀ gap).mp (hM.trans_le hM')
  have hdiff : (n-k)^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.sub_le ..) _
  have H := block_step (k:=k) hdiff (Nat.pow_le_pow_left (Nat.le_succ n) 2)
  have H' : B k n * (n^2-(n-k)^2).choose k ≤ B k (n+k) := by
    exact H.trans_eq (congrArg (fun z : ℕ => (bounded (n+k) (z^2)).card) (show n = n+k-k by omega))
  let d := n^2-(n-k)^2
  have hd : (d:ℝ) = (n:ℝ)^2-((n:ℝ)-k)^2 := by
    dsimp [d]; rw [Nat.cast_sub hdiff, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hnk]
  have hdk : k ≤ d+1 := by
    have : k ≤ d := by
      have h := Nat.sub_add_cancel hnk
      have h' := Nat.sub_add_cancel hdiff
      change k ≤ n^2-(n-k)^2
      nlinarith only [h', h, Nat.mul_le_mul_left k hnk, Nat.le_mul_self k]
    omega
  have lin : s * ((n:ℝ)+k) ≤ (d+1-k : ℕ) := by
    rw [Nat.cast_sub hdk, Nat.cast_add_one, hd]
    nlinarith only [hnum]
  have hp := pow_le_pow_left₀ (mul_nonneg hspos (by positivity)) lin k
  have hb := Nat.pow_le_choose (α:=ℝ) k d
  have hs_pow : s^k = r^k * k.factorial := by
    rw [show s = _ from rfl, mul_pow, Real.rpow_inv_natCast_pow (by positivity) hk.ne']
  rw [mul_pow, hs_pow] at hp
  have hchoose : r^k * ((n:ℝ)+k)^k ≤ d.choose k := by
    have Hc := (div_le_iff₀ (show (0:ℝ) < k.factorial by positivity)).mp hb
    apply le_of_mul_le_mul_right (a := (k.factorial : ℝ)) _ (by positivity)
    calc
      _ = (r^k * k.factorial) * ((n:ℝ)+k)^k := by ring
      _ ≤ _ := hp.trans Hc
  have hfac : ((n+k).factorial : ℝ) ≤ n.factorial * ((n:ℝ)+k)^k := by
    have ha := Nat.ascFactorial_le_pow_add n k
    rw [← Nat.factorial_mul_ascFactorial]
    push_cast
    gcongr
    exact_mod_cast ha
  have HC : (B k n:ℝ) * (d.choose k : ℝ) ≤ B k (n+k) := by exact_mod_cast H'
  calc
    _ ≤ (B k n:ℝ) * (r^k * (n.factorial * ((n:ℝ)+k)^k)) := by gcongr
    _ = (B k n * (r^k * ((n:ℝ)+k)^k)) * n.factorial := by ring
    _ ≤ _ := by gcongr; exact (mul_le_mul_of_nonneg_left hchoose (by positivity)).trans HC

end SquareBarrier
open Filter Real
open scoped Topology

namespace SquareBarrier

theorem factorial_root : Tendsto (fun n : ℕ => (n.factorial : ℝ)^((n:ℝ)⁻¹) / n)
    atTop (𝓝 (Real.exp (-1))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have hs := Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have hinv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
  have h : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n) * (n:ℝ)⁻¹ +
    (Real.log 2 * (n:ℝ)⁻¹ + Real.log n / n)/2 - 1) atTop (𝓝 (-1)) := by
    simpa using (((hs.mul hinv).add (((hinv.const_mul (Real.log 2)).add hlog).div_const 2)).sub_const 1)
  apply (Real.continuous_exp.continuousAt.tendsto.comp h).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [Function.comp_apply]
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hn'.ne', Real.log_div hn'.ne' (by positivity), Real.log_exp]
  have heq : (Real.log (n.factorial : ℝ) - 1/2*(Real.log 2 + Real.log n) -
      n*(Real.log n - 1)) * (n:ℝ)⁻¹ + (Real.log 2*(n:ℝ)⁻¹ + Real.log n/n)/2 - 1 =
      Real.log (n.factorial : ℝ) * (n:ℝ)⁻¹ - Real.log n := by field_simp; ring
  rw [heq, Real.exp_sub, Real.exp_log hn', Real.rpow_def_of_pos (by positivity)]

end SquareBarrier

namespace SquareBarrier
theorem factorial_minorant {B : ℕ → ℕ} {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : 0 < r)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < B n)
    (hs : ∀ᶠ n : ℕ in atTop, (B n : ℝ) * (r^k * ((n+k).factorial : ℝ)) ≤
        (B (n+k) : ℝ) * (n.factorial : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * r^n * n.factorial ≤ B n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hp.and hs)
  let T := max 1 r ^ (N+k) * ((N+k).factorial : ℝ)
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨T⁻¹, inv_pos.mpr hT, eventually_atTop.mpr ⟨N, ?_⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases small : n < N+k
    · have ha : r^n ≤ max 1 r ^ (N+k) :=
        (pow_le_pow_left₀ hr.le (le_max_right 1 r) n).trans
          (pow_le_pow_right₀ (le_max_left 1 r) small.le)
      have hb : (n.factorial : ℝ) ≤ (N+k).factorial := by exact_mod_cast Nat.factorial_le small.le
      have hbound : r^n * n.factorial ≤ T := mul_le_mul ha hb (by positivity) (by positivity)
      have : (1:ℝ) ≤ B n := by exact_mod_cast (hN n hn).1
      calc
        _ = (r^n * n.factorial) / T := by ring
        _ ≤ 1 := (div_le_one hT).mpr hbound
        _ ≤ _ := this
    · let m := n-k
      have hm : N ≤ m := by dsimp [m]; omega
      have heq : m+k=n := by dsimp [m]; omega
      have hi := ih m (by dsimp [m]; omega) hm
      have hs' := (hN m hm).2
      rw [heq] at hs'
      have facpos : (0:ℝ) < m.factorial := by positivity
      apply le_of_mul_le_mul_right (a := (m.factorial : ℝ)) _ facpos
      calc
        _ = (T⁻¹ * r^m * m.factorial) * (r^k * n.factorial) := by
          rw [← heq, pow_add]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right hi (by positivity)).trans hs'
end SquareBarrier
open Filter Real
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_oeis_a242105.main := by
  let a := OMA.S_oeis_a242105.a
  change Tendsto (fun n : ℕ => (a n : ℝ) ^ (1 / (n:ℝ)) / n) atTop (𝓝 2)
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨u,hu,hu2⟩ := exists_between (max_lt ht (by norm_num : (0:ℝ)<2))
    let L := Real.exp (-1)
    let r := u / L
    have hL : 0 < L := Real.exp_pos _
    have hr : 0 < r := div_pos ((le_max_right _ _).trans_lt hu) hL
    have hrL : r * L = u := div_mul_cancel₀ u hL.ne'
    have H := SquareBarrier.factorial_root.const_mul r
    change Tendsto _ _ (𝓝 (r*L)) at H
    rw [hrL] at H
    obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and (H.eventually_lt_const hu2)).exists
    have hkc : 0 < (k:ℝ) := by exact_mod_cast hk
    have hbound : r * (k.factorial : ℝ)^((k:ℝ)⁻¹) < 2*k := by
      apply (div_lt_iff₀ hkc).mp
      simpa [mul_div_assoc] using hk'
    have hp := (eventually_ge_atTop (2*k+2)).mono (fun n hn => SquareBarrier.b_pos k n hn)
    obtain ⟨c,hc,hc'⟩ := SquareBarrier.factorial_minorant hk hr hp (SquareBarrier.growth_step hk hr hbound)
    have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)
    have clim : Tendsto (fun n : ℕ => c^((n:ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=c)).rpow invlim (Or.inl hc.ne')
    have lm := (clim.mul_const r).mul SquareBarrier.factorial_root
    simp only [one_mul] at lm
    change Tendsto _ _ (𝓝 (r*L)) at lm
    rw [hrL] at lm
    filter_upwards [lm.eventually_const_lt ((le_max_left _ _).trans_lt hu), hc',
      eventually_gt_atTop (0:ℕ)] with n hn hcount hn0
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
    have ha : (SquareBarrier.B k n : ℝ) ≤ a n := by exact_mod_cast SquareBarrier.b_le k n
    have hh := Real.rpow_le_rpow (show 0 ≤ c*r^n*n.factorial by positivity)
      (hcount.trans ha) (inv_nonneg.mpr hnr.le)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hc.le (by positivity),
        Real.pow_rpow_inv_natCast hr.le hn0.ne'] at hh
    simp only [one_div]
    exact hn.trans_le <| by simpa [mul_div_assoc] using div_le_div_of_nonneg_right hh hnr.le
  · intro t ht
    have H : Tendsto (fun n : ℕ => (1:ℝ)/n + 2) atTop (𝓝 2) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).add_const 2
    filter_upwards [H.eventually_lt_const ht, eventually_gt_atTop (0:ℕ)] with n hn hn0
    have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
    have up : (a n : ℝ) ≤ (1+2*(n:ℝ))^n := SquareBarrier.upper n
    have hh := Real.rpow_le_rpow (by positivity) up (inv_nonneg.mpr hnr.le)
    rw [Real.pow_rpow_inv_natCast (by positivity) hn0.ne'] at hh
    simp only [one_div]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right hh hnr.le) ?_
    simpa [add_div, hnr.ne'] using hn
