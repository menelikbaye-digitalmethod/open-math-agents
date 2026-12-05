import OMAStatements.S_mo_480028
import Mathlib

namespace OMA

open S_mo_480028

private theorem binaryValue : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

-- A nonzero product vector determines the support of its input.
private theorem detectsSupport {n : ℕ} (x : Fin n → ZMod 2) (hx : products x ≠ 0) (i : Fin n) :
    x i ≠ 0 ↔ ∃ e : Edge n, (i = e.val.1 ∨ i = e.val.2) ∧ products x e ≠ 0 := by
  constructor
  · intro hi
    have he : ∃ e : Edge n, products x e ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    obtain ⟨e, he⟩ := he
    have he₁ : x e.val.1 ≠ 0 := fun h => he (by simp [products, h])
    have he₂ : x e.val.2 ≠ 0 := fun h => he (by simp [products, h])
    have hother : ∃ j, i ≠ j ∧ x j ≠ 0 := by
      by_cases h : i = e.val.1
      · exact ⟨e.val.2, h.trans_ne (ne_of_lt e.prop), he₂⟩
      · exact ⟨e.val.1, h, he₁⟩
    obtain ⟨j, hij, hj⟩ := hother
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨⟨(i, j), h⟩, Or.inl rfl, mul_ne_zero hi hj⟩
    · exact ⟨⟨(j, i), h⟩, Or.inr rfl, mul_ne_zero hj hi⟩
  · rintro ⟨e, h | h, he⟩ hi
    · exact he (by simp [products, ← h, hi])
    · exact he (by simp [products, ← h, hi])

private theorem productsInjective {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : products x ≠ 0) (h : products x = products y) : x = y := by
  have hy : products y ≠ 0 := h ▸ hx
  funext i
  have hsy := detectsSupport y hy i
  rw [← h] at hsy
  have hs := (detectsSupport x hx i).trans hsy.symm
  by_cases hxi : x i = 0
  · exact hxi.trans ((not_iff_not.mp hs).mp hxi).symm
  · exact ((binaryValue _).resolve_left hxi).trans ((binaryValue _).resolve_left (hs.mp hxi)).symm

-- Taking a mixed difference in the coordinates i and j isolates their pair product.
private theorem mixedDifference {n : ℕ} (p : Edge n) (x : Fin n → ZMod 2) :
    let u : Fin n → ZMod 2 := Pi.single p.val.1 1
    let v : Fin n → ZMod 2 := Pi.single p.val.2 1
    products (x + u + v) - products (x + u) - products (x + v) + products x =
      Pi.single p 1 := by
  classical
  dsimp only
  let u : Fin n → ZMod 2 := Pi.single p.val.1 1
  let v : Fin n → ZMod 2 := Pi.single p.val.2 1
  funext e
  change products (x + u + v) e - products (x + u) e - products (x + v) e + products x e =
    (Pi.single p (1 : ZMod 2) : Edge n → ZMod 2) e
  have hpair : u e.val.1 * v e.val.2 + v e.val.1 * u e.val.2 = (Pi.single p (1 : ZMod 2) : Edge n → ZMod 2) e := by
    have hforward : (e.val.1 = p.val.1 ∧ e.val.2 = p.val.2) ↔ e = p := by
      constructor
      · exact fun h => Subtype.ext (Prod.ext h.1 h.2)
      · rintro rfl
        exact ⟨rfl, rfl⟩
    have hreverse : ¬ (e.val.1 = p.val.2 ∧ e.val.2 = p.val.1) := by
      rintro ⟨h₁, h₂⟩
      have he := e.prop
      rw [h₁, h₂] at he
      exact (not_lt_of_ge p.prop.le) he
    simp only [u, v, Pi.single_apply]
    split_ifs <;> simp_all
  rw [← hpair]
  simp only [products, Pi.add_apply]
  ring

private theorem outsideCard {n : ℕ} (L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (hL : L ≠ 0) : 2 ^ (n - 2) ≤ ((productSet n).filter (fun y => L y ≠ 0)).card := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Edge n, L (Pi.single p 1) ≠ 0 := by
    by_contra! h
    apply hL
    apply (Pi.basisFun (ZMod 2) (Edge n)).ext
    intro p
    simpa [Pi.basisFun_apply] using h p
  let D : Finset (Fin n) := (Finset.univ.erase p.val.1).erase p.val.2
  let Base := D → ZMod 2
  let u : Fin n → ZMod 2 := Pi.single p.val.1 1
  let v : Fin n → ZMod 2 := Pi.single p.val.2 1
  let lift (a : Base) (i : Fin n) : ZMod 2 :=
    if hi : i ∈ D then a ⟨i, hi⟩ else 0
  have huv (i : D) : u i = 0 ∧ v i = 0 := by
    have hi := i.prop
    simp only [D, Finset.mem_erase, Finset.mem_univ, and_true] at hi
    simp [u, v, hi.1, hi.2]
  have chooseVector (a : Base) :
      ∃ x : Fin n → ZMod 2, L (products x) ≠ 0 ∧ ∀ i : D, x i = a i := by
    by_contra hn
    have h (x : Fin n → ZMod 2) (hx : ∀ i : D, x i = a i) : L (products x) = 0 := by
      by_contra hLx
      exact hn ⟨x, hLx, hx⟩
    have h0 : ∀ i : D, lift a i = a i := fun i => dif_pos i.prop
    have h1 : ∀ i : D, (lift a + u) i = a i := fun i => by simp [h0 i, (huv i).1]
    have h2 : ∀ i : D, (lift a + v) i = a i := fun i => by simp [h0 i, (huv i).2]
    have h3 : ∀ i : D, (lift a + u + v) i = a i := fun i => by simp [h1 i, (huv i).2]
    have he := congrArg L (mixedDifference p (lift a))
    change L (products (lift a + u + v) - products (lift a + u) -
      products (lift a + v) + products (lift a)) = L (Pi.single p 1) at he
    rw [map_add, map_sub, map_sub, h _ h3, h _ h1, h _ h2, h _ h0] at he
    exact hp (by simpa using he.symm)
  let into (a : Base) : (productSet n).filter (fun y => L y ≠ 0) :=
    ⟨products (chooseVector a).choose, Finset.mem_filter.2
      ⟨Finset.mem_image_of_mem products (Finset.mem_univ _), (chooseVector a).choose_spec.1⟩⟩
  have hinj : Function.Injective into := by
    intro a b hab
    have hxab : products (chooseVector a).choose = products (chooseVector b).choose :=
      congrArg Subtype.val hab
    have hx : products (chooseVector a).choose ≠ 0 := by
      intro hz
      exact (chooseVector a).choose_spec.1 (by rw [hz, map_zero])
    have he := productsInjective hx hxab
    funext i
    rw [← (chooseVector a).choose_spec.2 i, ← (chooseVector b).choose_spec.2 i, he]
  have hcard : D.card = n - 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · exact Finset.mem_erase.2 ⟨ne_of_gt p.prop, Finset.mem_univ _⟩
  have h := Fintype.card_le_of_injective into hinj
  change Fintype.card (D → ZMod 2) ≤ Fintype.card ↥((productSet n).filter (fun y => L y ≠ 0)) at h
  rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, Fintype.card_coe, hcard] at h
  exact h

private theorem coordinateCard {n : ℕ} (p : Edge n) :
    ((productSet n).filter (fun y => y p ≠ 0)).card ≤ 2 ^ (n - 2) := by
  classical
  let D : Finset (Fin n) := (Finset.univ.erase p.val.1).erase p.val.2
  let N := (productSet n).filter (fun y => y p ≠ 0)
  have existsPreimage (y : N) : ∃ x : Fin n → ZMod 2, products x = y.val :=
    (Finset.mem_image.mp (Finset.mem_filter.mp y.prop).1).imp (fun _ h => h.2)
  let restrict (y : N) (i : D) := (existsPreimage y).choose i
  have hfixed (y : N) :
      (existsPreimage y).choose p.val.1 = 1 ∧ (existsPreimage y).choose p.val.2 = 1 := by
    have hne : y.val p ≠ 0 := (Finset.mem_filter.mp y.prop).2
    rw [← (existsPreimage y).choose_spec, products] at hne
    refine ⟨(binaryValue _).resolve_left ?_, (binaryValue _).resolve_left ?_⟩
    · intro h
      exact hne (by rw [h, zero_mul])
    · intro h
      exact hne (by rw [h, mul_zero])
  have hinj : Function.Injective restrict := by
    intro y z he
    have h : (existsPreimage y).choose = (existsPreimage z).choose := by
      funext i
      by_cases hi : i = p.val.1
      · rw [hi, (hfixed y).1, (hfixed z).1]
      by_cases hj : i = p.val.2
      · rw [hj, (hfixed y).2, (hfixed z).2]
      exact congrFun he ⟨i, by simp [D, hi, hj]⟩
    apply Subtype.ext
    calc
      y.val = products (existsPreimage y).choose := (existsPreimage y).choose_spec.symm
      _ = products (existsPreimage z).choose := congrArg products h
      _ = z.val := (existsPreimage z).choose_spec
  have hD : D.card = n - 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · exact Finset.mem_erase.2 ⟨ne_of_gt p.prop, Finset.mem_univ _⟩
  have h := Fintype.card_le_of_injective restrict hinj
  rw [Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_coe, hD] at h
  exact h

end OMA

open OMA.S_mo_480028

theorem OMA.solution : type_of% @OMA.S_mo_480028.main := by
  constructor
  · intro n L hL
    calc
      ((productSet n).filter (fun y => L y = 0)).card + 2 ^ (n - 2) ≤
          ((productSet n).filter (fun y => L y = 0)).card +
            ((productSet n).filter (fun y => L y ≠ 0)).card :=
        Nat.add_le_add_left (OMA.outsideCard L hL) _
      _ = _ := Finset.card_filter_add_card_filter_not _
  · intro n hn
    classical
    let p : Edge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by change (0 : ℕ) < 1; omega⟩
    let L : (Edge n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := LinearMap.proj p
    have hL : L ≠ 0 := by
      intro h
      have he := LinearMap.congr_fun h (Pi.single p 1)
      simp [L] at he
    refine ⟨L, hL, ?_⟩
    have he : ((productSet n).filter (fun y => L y ≠ 0)).card = 2 ^ (n - 2) :=
      le_antisymm (OMA.coordinateCard p) (OMA.outsideCard L hL)
    rw [← he, Finset.card_filter_add_card_filter_not]
