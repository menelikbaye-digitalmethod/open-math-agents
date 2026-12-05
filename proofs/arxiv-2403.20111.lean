import OMAStatements.S_arxiv_2403_20111

open scoped BigOperators

namespace Arxiv240320111Proof

open OMA.S_arxiv_2403_20111

private def expHom (d : ℕ) : (Fin d →₀ ℕ) →+ Exponent d where
  toFun m i := (m i : ℤ)
  map_zero' := by
    ext i
    simp
  map_add' m₁ m₂ := by
    ext i
    simp

private lemma expHom_injective (d : ℕ) : Function.Injective (expHom d) := by
  intro m₁ m₂ h
  ext i
  exact Int.ofNat.inj (congrFun h i)

private def monSubmonoid (d : ℕ) : Submonoid (AddMonoidAlgebra ℤ (Fin d →₀ ℕ)) where
  carrier := { x | ∃ m : Fin d →₀ ℕ, x = AddMonoidAlgebra.single m (1 : ℤ) }
  one_mem' := ⟨0, by simp [AddMonoidAlgebra.one_def]⟩
  mul_mem' := by
    rintro _ _ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
    exact ⟨m₁ + m₂, by simp⟩

private noncomputable def laurentLocMap (d : ℕ) :
    (monSubmonoid d).LocalizationMap (Laurent d) where
  toFun := AddMonoidAlgebra.mapDomainRingHom ℤ (expHom d)
  map_mul' := (AddMonoidAlgebra.mapDomainRingHom ℤ (expHom d)).map_mul
  isLocalizationMap :=
    { map_units := by
        rintro ⟨_, m, rfl⟩
        refine isUnit_iff_exists_inv.mpr ⟨AddMonoidAlgebra.single (-expHom d m) (1 : ℤ), ?_⟩
        simp [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
          AddMonoidAlgebra.one_def]
      surj := fun z => by
        let m : Fin d →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun i => z.coeff.support.sup (fun a => (-a i).toNat))
        let s : monSubmonoid d := ⟨AddMonoidAlgebra.single m (1 : ℤ), m, rfl⟩
        let shift (a : Exponent d) : Fin d →₀ ℕ :=
          Finsupp.equivFunOnFinite.symm (fun i => (a i + (m i : ℤ)).toNat)
        let x : AddMonoidAlgebra ℤ (Fin d →₀ ℕ) :=
          ∑ a ∈ z.coeff.support, AddMonoidAlgebra.single (shift a) (z.coeff a)
        refine ⟨(x, s), ?_⟩
        have hshift : ∀ a ∈ z.coeff.support, expHom d (shift a) = a + expHom d m := by
          intro a ha
          ext i
          have hle : (-a i).toNat ≤ m i := by
            change (-a i).toNat ≤ z.coeff.support.sup (fun b => (-b i).toNat)
            exact Finset.le_sup (f := fun b => (-b i).toNat) ha
          have hnonneg : 0 ≤ a i + (m i : ℤ) := by omega
          change ((a i + (m i : ℤ)).toNat : ℤ) = a i + (m i : ℤ)
          exact Int.toNat_of_nonneg hnonneg
        have hx : AddMonoidAlgebra.mapDomainRingHom ℤ (expHom d) x =
            ∑ a ∈ z.coeff.support, AddMonoidAlgebra.single (a + expHom d m) (z.coeff a) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
            hshift a ha]
        rw [hx, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
        conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single z]
        rw [Finsupp.sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp
      exists_of_eq := fun h => by
        have hinj := AddMonoidAlgebra.mapDomain_injective (R := ℤ) (expHom_injective d)
        exact ⟨1, by rw [hinj h]⟩ }

private theorem prime_of_irreducible_laurent {d : ℕ} {f : Laurent d} (hf : Irreducible f) :
    Prime f := by
  have : UniqueFactorizationMonoid (AddMonoidAlgebra ℤ (Fin d →₀ ℕ)) :=
    inferInstanceAs (UniqueFactorizationMonoid (MvPolynomial (Fin d) ℤ))
  have : UniqueFactorizationMonoid (Laurent d) := (laurentLocMap d).uniqueFactorizationMonoid
  exact UniqueFactorizationMonoid.irreducible_iff_prime.mp hf

private noncomputable def conv {d : ℕ} (g : Exponent d → ℝ) (a : Exponent d) : Laurent d →+ ℝ where
  toFun u := ∑ b ∈ u.coeff.support, (u.coeff b : ℝ) * g (a - b)
  map_zero' := by simp
  map_add' u v := by
    change (u.coeff + v.coeff).sum (fun b c => (c : ℝ) * g (a - b)) =
      u.coeff.sum (fun b c => (c : ℝ) * g (a - b)) +
      v.coeff.sum (fun b c => (c : ℝ) * g (a - b))
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

private lemma conv_single {d : ℕ} (g : Exponent d → ℝ) (a m : Exponent d) (c : ℤ) :
    conv g a (AddMonoidAlgebra.single m c) = (c : ℝ) * g (a - m) := by
  change (Finsupp.single m c).sum (fun b r => (r : ℝ) * g (a - b)) = _
  rw [Finsupp.sum_single_index (by simp)]

private lemma conv_mul {d : ℕ} (g : Exponent d → ℝ) (a : Exponent d) (u v : Laurent d) :
    conv g a (u * v) = ∑ b ∈ u.coeff.support, (u.coeff b : ℝ) * conv g (a - b) v := by
  rw [AddMonoidAlgebra.mul_def]
  simp only [Finsupp.sum, map_sum, conv_single, Int.cast_mul, mul_assoc, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  change ∑ c ∈ v.coeff.support, (v.coeff c : ℝ) * g (a - (b + c)) =
    ∑ c ∈ v.coeff.support, (v.coeff c : ℝ) * g (a - b - c)
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sub_add_eq_sub_sub]

private lemma coeff_mul_cast_eq {d : ℕ} (u v : Laurent d) (a : Exponent d) :
    ((u * v).coeff a : ℝ) = ∑ b ∈ u.coeff.support, (u.coeff b : ℝ) * (v.coeff (a - b) : ℝ) := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp only [Finsupp.sum, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [neg_add_eq_sub]

private lemma int_eq_zero_of_abs_lt_one {z : ℤ} (hz : |(z : ℝ)| < 1) : z = 0 := by
  have hcast : (z.natAbs : ℝ) < 1 := by
    rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have hnat : z.natAbs < 1 := by exact_mod_cast hcast
  exact Int.natAbs_eq_zero.mp (by omega)

private lemma abs_conv_lt_of_far {d : ℕ} {g : Exponent d → ℝ} {F : Finset (Exponent d)}
    {ε : ℝ} {R H : ℕ} (hH : 1 ≤ H)
    (hF : ∀ K : Finset (Exponent d), Disjoint K F → ∑ x ∈ K, |g x| < ε)
    (hR : ∀ x ∈ F, ∀ i : Fin d, (x i).natAbs < R)
    {p : Laurent d} {S : Set (Exponent d)} (hp : InSupportWithBound p S H)
    {a : Exponent d} (hfar : ∀ b ∈ S, ∃ i : Fin d, R ≤ (a i - b i).natAbs) :
    |conv g a p| < (H : ℝ) * ε := by
  let K : Finset (Exponent d) := p.coeff.support.image (fun b => a - b)
  have hdisj : Disjoint K F := by
    rw [Finset.disjoint_left]
    intro x hxK hxF
    rcases Finset.mem_image.mp hxK with ⟨b, hb, rfl⟩
    have hbS : b ∈ S := hp.1 hb
    rcases hfar b hbS with ⟨i, hi⟩
    have hlt := hR (a - b) hxF i
    exact not_lt_of_ge hi hlt
  have hK : ∑ x ∈ K, |g x| < ε := hF K hdisj
  have hsum_eq : ∑ b ∈ p.coeff.support, |g (a - b)| = ∑ x ∈ K, |g x| := by
    symm
    exact Finset.sum_image fun b₁ _ b₂ _ h => sub_right_injective h
  have hbound : |conv g a p| ≤ (H : ℝ) * ∑ b ∈ p.coeff.support, |g (a - b)| := by
    calc
      |conv g a p| = |∑ b ∈ p.coeff.support, (p.coeff b : ℝ) * g (a - b)| := rfl
      _ ≤ ∑ b ∈ p.coeff.support, |(p.coeff b : ℝ) * g (a - b)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b ∈ p.coeff.support, |(p.coeff b : ℝ)| * |g (a - b)| := by
        refine Finset.sum_congr rfl fun b _ => abs_mul _ _
      _ ≤ ∑ b ∈ p.coeff.support, (H : ℝ) * |g (a - b)| := by
        refine Finset.sum_le_sum fun b _ => ?_
        have hcoeff : |(p.coeff b : ℝ)| ≤ (H : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          exact_mod_cast hp.2 b
        exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = (H : ℝ) * ∑ b ∈ p.coeff.support, |g (a - b)| := by rw [Finset.mul_sum]
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  calc
    |conv g a p| ≤ (H : ℝ) * ∑ b ∈ p.coeff.support, |g (a - b)| := hbound
    _ = (H : ℝ) * ∑ x ∈ K, |g x| := by rw [hsum_eq]
    _ < (H : ℝ) * ε := mul_lt_mul_of_pos_left hK hHpos

private theorem gap_theorem :
    ∀ (d : ℕ), 1 ≤ d → ∀ f : Laurent d, Irreducible f → HasQuasiInverse f →
      ∀ H : ℕ, 1 ≤ H → ∃ M : ℕ, 1 ≤ M ∧
        ∀ (S T : Set (Exponent d)), S.Nonempty → T.Nonempty →
          (∀ a ∈ S, ∀ b ∈ T, ∃ i : Fin d, M ≤ (a i - b i).natAbs) →
          ∀ (p q : Laurent d), InSupportWithBound p S H → InSupportWithBound q T H →
            f ∣ p + q → f ∣ p ∧ f ∣ q := by
  intro d _hd f hf_irr hqi H hH
  rcases hqi with ⟨g, h, hg_sum, hfh, hconv⟩
  let L1 : ℝ := ∑ b ∈ f.coeff.support, |(f.coeff b : ℝ)|
  let C : ℝ := max (1 : ℝ) L1
  have hC1 : (1 : ℝ) ≤ C := le_max_left _ _
  have hCL1 : L1 ≤ C := le_max_right _ _
  have hCpos : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC1
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  let ε : ℝ := 1 / (4 * (H : ℝ) * C)
  have hεpos : 0 < ε := by positivity
  have hHε_eq : (H : ℝ) * ε = 1 / (4 * C) := by
    dsimp [ε]
    field_simp
  have hHε_le : (H : ℝ) * ε ≤ 1 / 4 := by
    rw [hHε_eq]
    have h4 : (4 : ℝ) ≤ 4 * C := by linarith
    exact one_div_le_one_div_of_le (by norm_num) h4
  have hL1Hε : L1 * ((H : ℝ) * ε) < 1 := by
    have h1 : L1 * ((H : ℝ) * ε) ≤ C * (1 / (4 * C)) := by
      rw [hHε_eq]
      exact mul_le_mul_of_nonneg_right hCL1 (by positivity)
    have h2 : C * (1 / (4 * C)) = 1 / 4 := by field_simp
    linarith
  have hhs := hg_sum.hasSum
  rcases Metric.tendsto_atTop.mp hhs ε hεpos with ⟨F, hF_dist⟩
  have hF_tail : ∀ K : Finset (Exponent d), Disjoint K F → ∑ x ∈ K, |g x| < ε := by
    intro K hdisj
    have hdist : |(∑ x ∈ F, |g x|) - (∑' x, |g x|)| < ε := by
      simpa [Real.dist_eq] using hF_dist F le_rfl
    have hsum_le : ∑ x ∈ K ∪ F, |g x| ≤ ∑' x, |g x| :=
      hg_sum.sum_le_tsum (K ∪ F) (fun _ _ => abs_nonneg _)
    rw [Finset.sum_union hdisj] at hsum_le
    linarith [(abs_lt.mp hdist).1]
  let R : ℕ := 1 + F.sup (fun x => Finset.univ.sup (fun i : Fin d => (x i).natAbs))
  have hR_ge : 1 ≤ R := Nat.le_add_right 1 _
  have hR_bound : ∀ x ∈ F, ∀ i : Fin d, (x i).natAbs < R := by
    intro x hx i
    have h1 : (x i).natAbs ≤ Finset.univ.sup (fun j : Fin d => (x j).natAbs) :=
      Finset.le_sup (f := fun j : Fin d => (x j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin d => (x j).natAbs) ≤
        F.sup (fun y => Finset.univ.sup (fun j : Fin d => (y j).natAbs)) :=
      Finset.le_sup (f := fun y => Finset.univ.sup (fun j : Fin d => (y j).natAbs)) hx
    omega
  refine ⟨2 * R, by omega, ?_⟩
  intro S T _hS _hT hsep p q hp hq hdvd
  rcases hdvd with ⟨r, hr⟩
  have hconv_f : ∀ a : Exponent d, conv g a f = (h.coeff a : ℝ) := hconv
  have hconv_pq : ∀ a : Exponent d, conv g a p + conv g a q = ((r * h).coeff a : ℝ) := by
    intro a
    calc
      conv g a p + conv g a q = conv g a (p + q) := (map_add (conv g a) p q).symm
      _ = conv g a (r * f) := by rw [hr, mul_comm]
      _ = ∑ b ∈ r.coeff.support, (r.coeff b : ℝ) * conv g (a - b) f := conv_mul g a r f
      _ = ∑ b ∈ r.coeff.support, (r.coeff b : ℝ) * (h.coeff (a - b) : ℝ) := by
        refine Finset.sum_congr rfl fun b _ => by rw [hconv_f]
      _ = ((r * h).coeff a : ℝ) := (coeff_mul_cast_eq r h a).symm
  have hconv_fp : ∀ a : Exponent d,
      ∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * conv g (a - b) p = ((p * h).coeff a : ℝ) := by
    intro a
    calc
      ∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * conv g (a - b) p = conv g a (f * p) :=
        (conv_mul g a f p).symm
      _ = conv g a (p * f) := by rw [mul_comm]
      _ = ∑ b ∈ p.coeff.support, (p.coeff b : ℝ) * conv g (a - b) f := conv_mul g a p f
      _ = ∑ b ∈ p.coeff.support, (p.coeff b : ℝ) * (h.coeff (a - b) : ℝ) := by
        refine Finset.sum_congr rfl fun b _ => by rw [hconv_f]
      _ = ((p * h).coeff a : ℝ) := (coeff_mul_cast_eq p h a).symm
  have hfar_or : ∀ a : Exponent d,
      (∀ b ∈ S, ∃ i : Fin d, R ≤ (a i - b i).natAbs) ∨
      (∀ b ∈ T, ∃ i : Fin d, R ≤ (a i - b i).natAbs) := by
    intro a
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨s, hs, has⟩, ⟨t, ht, hat⟩⟩
    rcases hsep s hs t ht with ⟨i, hi⟩
    have h1 := has i
    have h2 := hat i
    omega
  let uFn : Exponent d → ℤ := fun a =>
    if |conv g a p| < (1 / 2 : ℝ) then 0 else (r * h).coeff a
  let u : Laurent d := AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset (r * h).coeff.support uFn (by
      intro a ha
      simp only [uFn] at ha
      split_ifs at ha with hlt
      · exact absurd rfl ha
      · exact Finsupp.mem_support_iff.mpr ha)
  have hu_coeff : ∀ a : Exponent d, u.coeff a = uFn a := fun a => rfl
  have hu_approx : ∀ a : Exponent d, |(u.coeff a : ℝ) - conv g a p| ≤ (H : ℝ) * ε := by
    intro a
    rcases hfar_or a with hfarS | hfarT
    · have hp_small : |conv g a p| < (H : ℝ) * ε :=
        abs_conv_lt_of_far hH hF_tail hR_bound hp hfarS
      have hp_half : |conv g a p| < (1 / 2 : ℝ) := by linarith
      rw [hu_coeff]
      simp only [uFn, if_pos hp_half, Int.cast_zero, zero_sub, abs_neg]
      exact le_of_lt hp_small
    · have hq_small : |conv g a q| < (H : ℝ) * ε :=
        abs_conv_lt_of_far hH hF_tail hR_bound hq hfarT
      have hu_eq : u.coeff a = (r * h).coeff a := by
        rw [hu_coeff]
        simp only [uFn]
        split_ifs with hlt
        · have hrh_small : |((r * h).coeff a : ℝ)| < 1 := by
            rw [← hconv_pq a]
            have htri := abs_add_le (conv g a p) (conv g a q)
            linarith
          exact (int_eq_zero_of_abs_lt_one hrh_small).symm
        · rfl
      rw [hu_eq, ← hconv_pq a]
      have hsub : conv g a p + conv g a q - conv g a p = conv g a q := by ring
      rw [hsub]
      exact le_of_lt hq_small
  have hfu : f * u = p * h := by
    apply AddMonoidAlgebra.coeff_injective
    ext a
    have hdiff : |(((f * u).coeff a - (p * h).coeff a : ℤ) : ℝ)| < 1 := by
      have hrew : (((f * u).coeff a - (p * h).coeff a : ℤ) : ℝ) =
          ∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * ((u.coeff (a - b) : ℝ) - conv g (a - b) p) := by
        push_cast
        rw [coeff_mul_cast_eq f u a, ← hconv_fp a, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun b _ => by ring
      rw [hrew]
      calc
        |∑ b ∈ f.coeff.support, (f.coeff b : ℝ) * ((u.coeff (a - b) : ℝ) - conv g (a - b) p)|
            ≤ ∑ b ∈ f.coeff.support,
                |(f.coeff b : ℝ) * ((u.coeff (a - b) : ℝ) - conv g (a - b) p)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ b ∈ f.coeff.support,
              |(f.coeff b : ℝ)| * |(u.coeff (a - b) : ℝ) - conv g (a - b) p| := by
            refine Finset.sum_congr rfl fun b _ => abs_mul _ _
        _ ≤ ∑ b ∈ f.coeff.support, |(f.coeff b : ℝ)| * ((H : ℝ) * ε) := by
            refine Finset.sum_le_sum fun b _ =>
              mul_le_mul_of_nonneg_left (hu_approx (a - b)) (abs_nonneg _)
        _ = L1 * ((H : ℝ) * ε) := by rw [← Finset.sum_mul]
        _ < 1 := hL1Hε
    exact sub_eq_zero.mp (int_eq_zero_of_abs_lt_one hdiff)
  have hf_prime : Prime f := prime_of_irreducible_laurent hf_irr
  have hf_dvd_ph : f ∣ p * h := ⟨u, hfu.symm⟩
  have hfp : f ∣ p := (hf_prime.dvd_or_dvd hf_dvd_ph).resolve_right hfh
  have hfq : f ∣ q := by
    have : f ∣ p + q := ⟨r, hr⟩
    exact (dvd_add_right hfp).mp this
  exact ⟨hfp, hfq⟩

end Arxiv240320111Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_20111.main :=
  Arxiv240320111Proof.gap_theorem
