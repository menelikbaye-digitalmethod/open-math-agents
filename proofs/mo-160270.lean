import OMAStatements.S_mo_160270
import Mathlib
open OMA.S_mo_160270
private theorem aux {k : Type*} [Field k] [Fintype k] (d r m : ℕ) (s g : B k) : T d r m s g = ∑ x : Fin m → Form k r, @ite ℕ (s + (∑ i, poly (x i) ^ d) = 0 ∧ ∀ p : B k, p ∣ g → (∀ i, p ∣ poly (x i)) → IsUnit p) (Classical.propDecidable _) 1 0 := by
  classical
  letI : GCDMonoid (B k) := UniqueFactorizationMonoid.toGCDMonoid _
  induction m generalizing s g with
  | zero =>
    simp [T, Fintype.sum_unique]
    congr 1
    apply propext
    constructor
    · rintro ⟨hs,hg⟩
      exact ⟨hs, fun p hp => isUnit_of_dvd_unit hp hg⟩
    · rintro ⟨hs,hg⟩
      exact ⟨hs,hg g dvd_rfl⟩
  | succ m ih =>
    change (∑ a : Form k r, T d r m (s + poly a ^ d) (GCDMonoid.gcd g (poly a))) = _
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Form k r)).sum_comp]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    apply Finset.sum_congr rfl
    intro x _
    simp [Fin.sum_univ_succ, Fin.forall_fin_succ, dvd_gcd_iff, add_assoc, Fin.consEquiv, and_imp]
private theorem count {k : Type*} [Field k] [Fintype k] (m d r : ℕ) : (M k m d r).card = T d r m (0 : B k) (0 : B k) := by
  classical
  rw [aux]
  simp [M, Finset.sum_boole]

theorem OMA.solution : type_of% @OMA.S_mo_160270.main := by
  intro k _ _ n d r h
  dsimp only
  exact ⟨count .., count .., fun _ => by rw [count, count]⟩
