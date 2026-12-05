import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_R1

-- Credit: @Oceanswave
/-! Odd-prime prefix-sum interval bijection, representation finiteness, and `ℕ∞` `limsup`
unboundedness bridge for `Erdos358.erdos_358.variants.prime_set.R1.H1`. -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_R1.H1 := by
  intro h2
  let p : ℕ → ℕ := Nat.nth Nat.Prime
  let P : ℕ → ℕ := fun m => ∑ i ∈ Finset.Icc 1 m, p i
  have hp_prime : ∀ i, (p i).Prime := fun i =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  have hp_two : ∀ i, 2 ≤ p i := fun i => (hp_prime i).two_le
  have hp_strict : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp_ge_id : ∀ i, i ≤ p i := hp_strict.id_le
  have hP_strict : StrictMono P := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    dsimp only [P]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have := hp_two (m + 1)
    omega
  have hfin : ∀ n : ℕ, 1 ≤ n → (Erdos358.intervalRepresentations p n).Finite := by
    intro n hn
    refine ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n : Finset (ℕ × ℕ)).finite_toSet).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, hsum⟩
    have huv : u ≤ v := by
      by_contra hlt
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hsum
      omega
    have hv_le : v ≤ n := by
      have hv_mem : v ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨huv, le_rfl⟩
      have h1 : p v ≤ ∑ i ∈ Finset.Icc u v, p i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv_mem
      have h2 := hp_ge_id v
      omega
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, hv_le⟩⟩)
  have hunbounded : ∀ k : ℕ, ∃ n : ℕ, k ≤ Erdos358.f p n := by
    intro k
    obtain ⟨n, hn, s, hscard, hs⟩ := h2 k
    have : Finite (Erdos358.intervalRepresentations p n) := (hfin n hn).to_subtype
    let b : s → ℕ := fun a => Classical.choose (hs a.1 a.2)
    have hb : ∀ a : s, P a.1 + n = P (b a) := fun a => Classical.choose_spec (hs a.1 a.2)
    let φ : s → Erdos358.intervalRepresentations p n := fun a =>
      ⟨(a.1 + 1, b a), by
        have hlt : a.1 < b a := hP_strict.lt_iff_lt.mp (by have := hb a; omega)
        refine ⟨by omega, by omega, ?_⟩
        have hunion : Finset.Icc 1 (b a) = Finset.Icc 1 a.1 ∪ Finset.Icc (a.1 + 1) (b a) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_union]
          omega
        have hdisj : Disjoint (Finset.Icc 1 a.1) (Finset.Icc (a.1 + 1) (b a)) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_Icc] at hi1 hi2
          omega
        have hPeq : P (b a) = P a.1 + ∑ i ∈ Finset.Icc (a.1 + 1) (b a), p i := by
          dsimp only [P]
          rw [hunion, Finset.sum_union hdisj]
        have := hb a
        omega⟩
    have hφ_inj : Function.Injective φ := by
      intro a₁ a₂ h
      have h1 : a₁.1 + 1 = a₂.1 + 1 := congrArg (fun x => x.1.1) h
      exact Subtype.ext (by omega)
    have hle : Nat.card s ≤ Nat.card (Erdos358.intervalRepresentations p n) :=
      Nat.card_le_card_of_injective φ hφ_inj
    have hsc : Nat.card s = k := by rw [Nat.card_eq_fintype_card, Fintype.card_coe, hscard]
    exact ⟨n, by rw [Erdos358.f]; omega⟩
  have hge_all : ∀ M : ℕ, (M : ℕ∞) ≤ atTop.limsup (fun n => (Erdos358.f p n : ℕ∞)) := by
    intro M
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro N
    let B := (Finset.range N).sup (Erdos358.f p)
    obtain ⟨n, hn⟩ := hunbounded (max M (B + 1))
    have hNn : N ≤ n := by
      by_contra hlt
      have hleB : Erdos358.f p n ≤ B := Finset.le_sup (f := Erdos358.f p)
        (Finset.mem_range.mpr (by omega))
      have : B + 1 ≤ Erdos358.f p n := (le_max_right M (B + 1)).trans hn
      omega
    refine ⟨n, hNn, ?_⟩
    exact_mod_cast (le_max_left M (B + 1)).trans hn
  by_contra hne
  let L := atTop.limsup (fun n => (Erdos358.f p n : ℕ∞))
  have hL : (L.toNat : ℕ∞) = L := ENat.natCast_toNat hne
  have hle : ((L.toNat + 1 : ℕ) : ℕ∞) ≤ L := hge_all (L.toNat + 1)
  rw [← hL] at hle
  have : L.toNat + 1 ≤ L.toNat := by exact_mod_cast hle
  omega
