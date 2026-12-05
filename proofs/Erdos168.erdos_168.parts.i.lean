import FormalConjectures.ErdosProblems.«168»
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
The Graham–Spencer–Witsenhausen series for the nonternary density.
Splitting `{1, ..., N}` by the 6-coprime core reduces `F N` to the maximum
nonternary subset size `profile (N / c)` among 3-smooth numbers `≤ N / c`,
and dominated convergence gives the exact limit series `OMA.answer`.
-/

open scoped BigOperators Topology

namespace OMA
open Finset Filter

def smoothVal (p : ℕ × ℕ) : ℕ := 2 ^ p.1 * 3 ^ p.2

lemma smooth_pos (p : ℕ × ℕ) : 0 < smoothVal p := by unfold smoothVal; positivity

def smoothUpTo (n : ℕ) : Finset ℕ := ((range n ×ˢ range n).image smoothVal).filter (· ≤ n)

lemma mem_smooth {n d : ℕ} : d ∈ smoothUpTo n ↔ d ≤ n ∧ ∃ p, smoothVal p = d := by
  simp only [smoothUpTo, mem_filter, mem_image, mem_product, mem_range]
  constructor
  · rintro ⟨⟨p, _, rfl⟩, h⟩; exact ⟨h, p, rfl⟩
  · rintro ⟨h, p, rfl⟩
    exact ⟨⟨p, ⟨((Nat.lt_pow_self (by decide : 1 < 2)).trans_le (Nat.le_mul_of_pos_right _ (by positivity))).trans_le h,
      ((Nat.lt_pow_self (by decide : 1 < 3)).trans_le (Nat.le_mul_of_pos_left _ (by positivity))).trans_le h⟩, rfl⟩, h⟩

lemma smooth_inj : Function.Injective smoothVal := fun p q h => by
  have hf (r : ℕ × ℕ) : (smoothVal r).factorization = Finsupp.single 2 r.1 + Finsupp.single 3 r.2 := by
    rw [smoothVal, Nat.factorization_mul (by positivity) (by positivity),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  have he := congrArg Nat.factorization h; rw [hf, hf] at he
  exact Prod.ext (by simpa using congrArg (· 2) he) (by simpa using congrArg (· 3) he)

def profile (n : ℕ) : ℕ :=
  ((smoothUpTo n).powerset.filter fun s => ∀ x ∈ s, 2 * x ∉ s ∨ 3 * x ∉ s).sup card

def gain (d : ℕ) : ℕ := profile d - profile (d - 1)

lemma profile_spec (n : ℕ) :
    (∃ s ⊆ smoothUpTo n, Erdos168.NonTernary s ∧ s.card = profile n) ∧
    (∀ s ⊆ smoothUpTo n, Erdos168.NonTernary s → s.card ≤ profile n) := by
  let U := (smoothUpTo n).powerset.filter fun s => ∀ x ∈ s, 2 * x ∉ s ∨ 3 * x ∉ s
  have hnt_iff (v : Finset ℕ) : (∀ x ∈ v, 2 * x ∉ v ∨ 3 * x ∉ v) ↔ Erdos168.NonTernary v :=
    ⟨fun h x => if hx : x ∈ v then Or.inr (h x hx) else Or.inl hx,
      fun h x hx => (h x).resolve_left fun h' => h' hx⟩
  obtain ⟨s, hs, he⟩ := U.exists_mem_eq_sup ⟨∅, by simp [U]⟩ card
  have hs' := mem_filter.1 hs
  exact ⟨⟨s, mem_powerset.1 hs'.1, (hnt_iff s).1 hs'.2, he.symm⟩,
    fun v hv hnt => le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hv, (hnt_iff v).2 hnt⟩)⟩

lemma profile_mono : Monotone profile := fun a b hab => by
  obtain ⟨s, hs, ht, he⟩ := (profile_spec a).1
  exact he ▸ (profile_spec b).2 s (fun d hd => let ⟨hle, h⟩ := mem_smooth.1 (hs hd); mem_smooth.2 ⟨hle.trans hab, h⟩) ht

lemma gain_le (d : ℕ) : gain d ≤ 1 := by
  obtain ⟨s, hs, ht, he⟩ := (profile_spec d).1
  have hsub : s.erase d ⊆ smoothUpTo (d - 1) := fun x hx => by
    obtain ⟨hne, hxs⟩ := mem_erase.1 hx; obtain ⟨hle, p, rfl⟩ := mem_smooth.1 (hs hxs)
    exact mem_smooth.2 ⟨by omega, p, rfl⟩
  have hb := (profile_spec (d - 1)).2 _ hsub fun x => (ht x).imp (fun h hx => h (erase_subset _ _ hx))
    fun h => h.imp (fun h hx => h (erase_subset _ _ hx)) (fun h hx => h (erase_subset _ _ hx))
  have hcard : s.card ≤ (s.erase d).card + 1 :=
    if hd : d ∈ s then (card_erase_add_one hd).ge else by simp [erase_eq_of_notMem hd]
  unfold gain; omega

lemma gain_zero {d : ℕ} (h : d ∉ Set.range smoothVal) : gain d = 0 := by
  obtain ⟨s, hs, ht, hc⟩ := (profile_spec d).1
  have hle := (profile_spec (d - 1)).2 s (fun x hx => by
    obtain ⟨hle, hp⟩ := mem_smooth.1 (hs hx)
    have : x ≠ d := fun he => h (he ▸ hp)
    exact mem_smooth.2 ⟨by omega, hp⟩) ht
  unfold gain; omega

lemma core_unique {c c' : ℕ} {p q : ℕ × ℕ} (hc : c.Coprime 6) (hc' : c'.Coprime 6)
    (h : c * smoothVal p = c' * smoothVal q) : c = c' := by
  have hcs {k : ℕ} (hk : k.Coprime 6) (r : ℕ × ℕ) : k.Coprime (smoothVal r) :=
    Nat.coprime_mul_iff_right.2 ⟨(hk.of_dvd_right (by decide : 2 ∣ 6)).pow_right _,
      (hk.of_dvd_right (by decide : 3 ∣ 6)).pow_right _⟩
  exact Nat.dvd_antisymm ((hcs hc q).dvd_of_dvd_mul_right (h ▸ dvd_mul_right c _))
    ((hcs hc' p).dvd_of_dvd_mul_right (h.symm ▸ dvd_mul_right c' _))

lemma coprime_six (c : ℕ) : c.Coprime 6 ↔ ¬ 2 ∣ c ∧ ¬ 3 ∣ c := by
  change c.Coprime (2 * 3) ↔ _
  rw [Nat.coprime_mul_iff_right, Nat.coprime_comm.trans Nat.prime_two.coprime_iff_not_dvd,
    Nat.coprime_comm.trans Nat.prime_three.coprime_iff_not_dvd]

lemma core_exists (n : ℕ) (hn : 0 < n) : ∃ (c : ℕ) (p : ℕ × ℕ), c.Coprime 6 ∧ n = c * smoothVal p := by
  induction n using Nat.strong_induction_on with | h n ih =>
    by_cases h₂ : 2 ∣ n
    · obtain ⟨m, rfl⟩ := h₂; obtain ⟨c, p, hc, he⟩ := ih m (by omega) (by omega)
      exact ⟨c, (p.1 + 1, p.2), hc, by rw [he]; simp [smoothVal, pow_succ]; ring⟩
    by_cases h₃ : 3 ∣ n
    · obtain ⟨m, rfl⟩ := h₃; obtain ⟨c, p, hc, he⟩ := ih m (by omega) (by omega)
      exact ⟨c, (p.1, p.2 + 1), hc, by rw [he]; simp [smoothVal, pow_succ]; ring⟩
    exact ⟨n, (0, 0), (coprime_six n).2 ⟨h₂, h₃⟩, by simp [smoothVal]⟩

def cores (N : ℕ) : Finset ℕ := (Icc 1 N).filter (·.Coprime 6)

lemma mem_cores {N c : ℕ} : c ∈ cores N ↔ (0 < c ∧ c ≤ N) ∧ c.Coprime 6 := by
  simp [cores, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

def assemble (N : ℕ) (s : ℕ → Finset ℕ) : Finset ℕ := (cores N).biUnion fun c => (s c).image (c * ·)

lemma card_assemble {N : ℕ} {s : ℕ → Finset ℕ} (hs : ∀ c, s c ⊆ smoothUpTo (N / c)) :
    (assemble N s).card = ∑ c ∈ cores N, (s c).card := by
  rw [assemble, card_biUnion]
  · exact sum_congr rfl fun c hc => card_image_of_injective _ fun _ _ h => Nat.eq_of_mul_eq_mul_left (mem_cores.1 hc).1.1 h
  · intro c hc c' hc' hne
    refine disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨d, hd, he⟩ := mem_image.1 hn; obtain ⟨d', hd', he'⟩ := mem_image.1 hn'
    obtain ⟨_, p, rfl⟩ := mem_smooth.1 (hs c hd); obtain ⟨_, q, rfl⟩ := mem_smooth.1 (hs c' hd')
    exact hne (core_unique (mem_cores.1 hc).2 (mem_cores.1 hc').2 (he.trans he'.symm))

lemma F_sum (N : ℕ) : Erdos168.F N = ∑ d ∈ Icc 1 N, gain d * (cores (N / d)).card := by
  classical
  have hF : Erdos168.F N = ∑ c ∈ cores N, profile (N / c) := by
    refine le_antisymm (Finset.sup_le fun S hS => ?_) ?_
    · obtain ⟨hSnt, hSI⟩ := (Erdos168.mem_IntervalNonTernarySets_iff N S).1 hS
      let s (c : ℕ) := (smoothUpTo (N / c)).filter fun d => c * d ∈ S
      have hsub (c : ℕ) : s c ⊆ smoothUpTo (N / c) := filter_subset _ _
      have hnt (c : ℕ) : Erdos168.NonTernary (s c) := fun d => by_contra fun h => by
        push Not at h
        rcases hSnt (c * d) with hh | hh | hh
        · exact hh (mem_filter.1 h.1).2
        · exact hh (show c * (2 * d) = 2 * (c * d) by ring ▸ (mem_filter.1 h.2.1).2)
        · exact hh (show c * (3 * d) = 3 * (c * d) by ring ▸ (mem_filter.1 h.2.2).2)
      have hcov : S ⊆ assemble N s := fun n hn => by
        obtain ⟨hpos, hle⟩ := mem_Icc.1 (hSI hn)
        obtain ⟨c, p, hc, rfl⟩ := core_exists n hpos
        have hcpos : 0 < c := Nat.pos_of_ne_zero fun h => by subst h; simp at hpos
        refine mem_biUnion.2 ⟨c, mem_cores.2 ⟨⟨hcpos, (Nat.le_mul_of_pos_right c (smooth_pos p)).trans hle⟩, hc⟩,
          mem_image.2 ⟨smoothVal p, mem_filter.2 ⟨mem_smooth.2 ⟨(Nat.le_div_iff_mul_le hcpos).2 (by simpa [mul_comm] using hle), p, rfl⟩, hn⟩, rfl⟩⟩
      exact (card_le_card hcov).trans <| (card_assemble hsub).trans_le <|
        sum_le_sum fun c _ => (profile_spec (N / c)).2 (s c) (hsub c) (hnt c)
    · choose s hsub hnt hcard using fun c => (profile_spec (N / c)).1
      rw [← show (assemble N s).card = ∑ c ∈ cores N, profile (N / c) by rw [card_assemble hsub]; simp only [hcard]]
      refine le_sup ((Erdos168.mem_IntervalNonTernarySets_iff N _).2 ⟨fun n => by_contra fun h => ?_, fun n hn => ?_⟩)
      · push Not at h
        simp only [assemble, mem_biUnion, mem_image] at h
        obtain ⟨⟨c, hc, d, hd, he⟩, ⟨b, hb, e, hE, he₂⟩, ⟨a, ha, f, hf, he₃⟩⟩ := h
        obtain ⟨_, p, rfl⟩ := mem_smooth.1 (hsub c hd)
        obtain ⟨_, q, rfl⟩ := mem_smooth.1 (hsub b hE)
        obtain ⟨_, r, rfl⟩ := mem_smooth.1 (hsub a hf)
        have eq₂ : c * (2 * smoothVal p) = b * smoothVal q := by rw [he₂, ← he]; ring
        have eq₃ : c * (3 * smoothVal p) = a * smoothVal r := by rw [he₃, ← he]; ring
        have hcb := core_unique (mem_cores.1 hc).2 (mem_cores.1 hb).2 (show c * smoothVal (p.1 + 1, p.2) = b * smoothVal q by simp only [smoothVal, pow_succ] at eq₂ ⊢; linarith)
        have hca := core_unique (mem_cores.1 hc).2 (mem_cores.1 ha).2 (show c * smoothVal (p.1, p.2 + 1) = a * smoothVal r by simp only [smoothVal, pow_succ] at eq₃ ⊢; linarith)
        subst b a
        have h₂ := Nat.eq_of_mul_eq_mul_left (mem_cores.1 hc).1.1 eq₂
        have h₃ := Nat.eq_of_mul_eq_mul_left (mem_cores.1 hc).1.1 eq₃
        rcases hnt c (smoothVal p) with h | h | h
        · exact h hd
        · exact h (h₂ ▸ hE)
        · exact h (h₃ ▸ hf)
      · simp only [assemble, mem_biUnion, mem_image] at hn
        obtain ⟨c, hc, d, hd, rfl⟩ := hn
        obtain ⟨hle, p, rfl⟩ := mem_smooth.1 (hsub c hd)
        have hp := (mem_cores.1 hc).1.1
        exact mem_Icc.2 ⟨Nat.mul_pos hp (smooth_pos p), by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hp).1 hle⟩
  have hprof : ∀ m, profile m = ∑ d ∈ Icc 1 m, gain d := fun m => by
    induction m with
    | zero => simp [profile, smoothUpTo]
    | succ m ih =>
      rw [show Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) by ext; simp; omega,
        sum_insert (by simp), ← ih, gain, Nat.add_sub_cancel, Nat.sub_add_cancel (profile_mono (Nat.le_succ m))]
  rw [hF]
  calc ∑ c ∈ cores N, profile (N / c)
      = ∑ c ∈ cores N, ∑ d ∈ Icc 1 N, if d ≤ N / c then gain d else 0 := sum_congr rfl fun c _ => by
        rw [hprof, ← sum_filter]; congr 1; ext d; simp only [mem_filter, mem_Icc]; have := Nat.div_le_self N c; omega
    _ = _ := by
        rw [sum_comm]; refine sum_congr rfl fun d hd => ?_
        have hcf : (cores N).filter (fun c => d ≤ N / c) = cores (N / d) := by
          ext c; simp only [mem_filter, mem_cores]
          have hd' := (mem_Icc.1 hd).1
          exact ⟨fun ⟨⟨⟨hc, _⟩, hcop⟩, h⟩ => ⟨⟨hc, (Nat.le_div_iff_mul_le hd').2 (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hc).1 h)⟩, hcop⟩,
            fun ⟨⟨hc, h⟩, hcop⟩ => ⟨⟨⟨hc, h.trans (Nat.div_le_self _ _)⟩, hcop⟩, (Nat.le_div_iff_mul_le hc).2 (by simpa [mul_comm] using (Nat.le_div_iff_mul_le hd').1 h)⟩⟩
        rw [← sum_filter, hcf]; simp [mul_comm]

lemma cores_count (M : ℕ) : (cores M).card = (M + 5) / 6 + (M + 1) / 6 := by
  let R (r : ℕ) := (Icc 1 M).filter fun c => c % 6 = r
  have hR (r : ℕ) (hr : 0 < r) (hr' : r < 6) : (R r).card = (M + (6 - r)) / 6 := by
    rw [show R r = (range ((M + (6 - r)) / 6)).image fun i => 6 * i + r by
      ext c; simp only [R, mem_filter, mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨⟨_, hc⟩, hcr⟩ => ⟨c / 6, by omega, by omega⟩, fun ⟨i, hi, he⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩,
      card_image_of_injective _ fun _ _ h => by omega, card_range]
  have hres (c : ℕ) : c.Coprime 6 ↔ c % 6 = 1 ∨ c % 6 = 5 := by
    rw [coprime_six]; simp only [Nat.dvd_iff_mod_eq_zero]
    rw [← Nat.mod_mod_of_dvd c (by decide : 2 ∣ 6), ← Nat.mod_mod_of_dvd c (by decide : 3 ∣ 6)]; omega
  rw [show cores M = R 1 ∪ R 5 by ext c; simp only [cores, R, mem_filter, mem_union, hres]; tauto,
    card_union_of_disjoint (disjoint_left.2 (by simp only [R, mem_filter]; omega)), hR 1 (by decide) (by decide), hR 5 (by decide) (by decide)]

lemma cores_density (t : ℕ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => ((cores (N / t)).card : ℝ) / N) atTop (𝓝 (1 / (3 * (t : ℝ)))) := by
  have h₃ : 0 < (3 : ℝ) * t := by positivity
  have herr (N : ℕ) : |((cores (N / t)).card : ℝ) - (N : ℝ) / (3 * t)| ≤ 2 := by
    let q := N / (6 * t)
    have hq : q = (N / t) / 6 := by simp [q, Nat.div_div_eq_div_mul, mul_comm]
    have hlo : (2 : ℝ) * q ≤ (cores (N / t)).card := by exact_mod_cast (show 2 * q ≤ (cores (N / t)).card by rw [hq, cores_count]; omega)
    have hhi : ((cores (N / t)).card : ℝ) ≤ 2 * q + 2 := by exact_mod_cast (show (cores (N / t)).card ≤ 2 * q + 2 by rw [hq, cores_count]; omega)
    have hr : ((N % (6 * t) : ℕ) : ℝ) < 6 * (t : ℝ) := by exact_mod_cast Nat.mod_lt N (by positivity : 0 < 6 * t)
    have he : ((N % (6 * t) : ℕ) : ℝ) + 6 * (t : ℝ) * q = N := by exact_mod_cast Nat.mod_add_div N (6 * t)
    have h1 : (2 : ℝ) * q ≤ N / (3 * t) := (le_div_iff₀ h₃).2 (by linarith [Nat.cast_nonneg (α := ℝ) (N % (6 * t))])
    have h2 : (N : ℝ) / (3 * t) ≤ 2 * q + 2 := (div_le_iff₀ h₃).2 (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (2 : ℝ) / N) atTop (𝓝 0)) ε hε
  refine ⟨max M 1, fun N hN => ?_⟩
  have hp : (0 : ℝ) < N := by exact_mod_cast (le_max_right M 1).trans hN
  rw [Real.dist_eq, show ((cores (N / t)).card : ℝ) / N - 1 / (3 * (t : ℝ)) = (((cores (N / t)).card : ℝ) - (N : ℝ) / (3 * t)) / N by field_simp,
    abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (herr N) hp.le).trans_lt <| by
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) / N)] using hM N ((le_max_left _ _).trans hN)

noncomputable def term (N d : ℕ) : ℝ := (gain d : ℝ) * ((cores (N / d)).card : ℝ) / N

lemma limit_series :
    Tendsto (fun N => ∑' p : ℕ × ℕ, term N (smoothVal p)) atTop
      (𝓝 (∑' p : ℕ × ℕ, (gain (smoothVal p) : ℝ) / (3 * smoothVal p))) := by
  have hsum : Summable fun p : ℕ × ℕ => 1 / (smoothVal p : ℝ) := by
    have hEq (p : ℕ × ℕ) : 1 / (smoothVal p : ℝ) = (1 / 2 : ℝ) ^ p.1 * (1 / 3 : ℝ) ^ p.2 := by
      simp [smoothVal, one_div, inv_pow, mul_comm]
    simpa only [hEq] using (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_of_nonneg
      (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 3 : ℝ)‖ < 1)) (fun _ => by positivity) (fun _ => by positivity)
  refine tendsto_tsum_of_dominated_convergence hsum
    (fun p => by simpa only [term, ← mul_div_assoc, mul_one] using (cores_density _ (smooth_pos p)).const_mul (gain (smoothVal p) : ℝ))
    (Eventually.of_forall fun N p => ?_)
  set d := smoothVal p
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold term; positivity), term]
  have hc : ((cores (N / d)).card : ℝ) ≤ (N : ℝ) / d :=
    (by exact_mod_cast (by simpa [cores] using card_le_card (filter_subset _ (Icc 1 (N / d)))) :
      ((cores (N / d)).card : ℝ) ≤ ((N / d : ℕ) : ℝ)).trans Nat.cast_div_le
  have hg : (gain d : ℝ) ≤ 1 := by exact_mod_cast gain_le d
  calc _ ≤ ((cores (N / d)).card : ℝ) / N := div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)) (by positivity)
    _ ≤ (N / (d : ℝ)) / N := div_le_div_of_nonneg_right hc (by positivity)
    _ ≤ 1 / (d : ℝ) := by
      by_cases hN : N = 0
      · subst hN; simp
      · rw [div_right_comm, div_self (by exact_mod_cast hN)]

lemma term_series (N : ℕ) : (Erdos168.F N : ℝ) / N = ∑' p : ℕ × ℕ, term N (smoothVal p) := by
  have hr : Function.support (term N) ⊆ Set.range smoothVal := fun d hd => by_contra fun he => hd (by simp [term, gain_zero he])
  have hfin (d : ℕ) (hd : d ∉ Icc 1 N) : term N d = 0 := by
    by_cases h0 : d = 0
    · subst h0; simp [term, gain]
    · simp only [mem_Icc] at hd; simp [term, Nat.div_eq_of_lt (show N < d by omega), cores]
  rw [smooth_inj.tsum_eq hr, tsum_eq_sum hfin, F_sum]; push_cast; rw [sum_div]; rfl

end OMA

noncomputable def OMA.answer : ℝ := ∑' p : ℕ × ℕ, (OMA.gain (OMA.smoothVal p) : ℝ) / (3 * OMA.smoothVal p)

theorem OMA.solution : Erdos168.erdos_168.parts.i.answer = OMA.answer → type_of% @Erdos168.erdos_168.parts.i := by
  intro h; rw [h]; simpa only [OMA.answer, ← OMA.term_series] using OMA.limit_series
