import OMAStatements.S_oeis_a063909
import Mathlib

namespace OMA.W228

open OMA.S_oeis_a063909

lemma read_iff (P : ℕ → Prop) (o : ℕ) (n x : ℕ) :
    OMA.S_oeis_a063909.read P o o n x ↔ P x ∧ n = (below P x).card := by
  unfold OMA.S_oeis_a063909.read; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

lemma occurs_read (P : ℕ → Prop) (o x : ℕ) : occurs (OMA.S_oeis_a063909.read P o o) x ↔ P x := by
  unfold occurs; simp only [read_iff]
  exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

lemma occurs_map (f : ℕ → ℕ) (S : Stream) (z : ℕ) :
    occurs (mapValues f S) z ↔ ∃ y, occurs S y ∧ f y = z := by
  unfold occurs mapValues
  exact ⟨fun ⟨n, y, hy, hf⟩ => ⟨y, ⟨n, hy⟩, hf⟩, fun ⟨y, ⟨n, hy⟩, hf⟩ => ⟨n, y, hy, hf⟩⟩

lemma read_congr (P Q : ℕ → Prop) (o o' : ℕ) (h : ∀ x, P x ↔ Q x) :
    OMA.S_oeis_a063909.read P o o = OMA.S_oeis_a063909.read Q o' o' := by
  have hPQ : P = Q := funext fun x => propext (h x)
  subst hPQ
  funext n x; apply propext; rw [read_iff, read_iff]

lemma card_below_image (P Q : ℕ → Prop) (f : ℕ → ℕ)
    (hmono : ∀ a b, Q a → Q b → a < b → f a < f b)
    (himg : ∀ z, P z ↔ ∃ y, Q y ∧ f y = z) (x : ℕ) (hx : Q x) :
    (below P (f x)).card = (below Q x).card := by
  classical
  have key : below P (f x) = (below Q x).image f := by
    ext z
    simp only [below, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hz, hP⟩
      obtain ⟨y, hy, rfl⟩ := (himg z).1 hP
      refine ⟨y, ⟨?_, hy⟩, rfl⟩
      by_contra hc
      rcases (Nat.le_of_not_lt hc).lt_or_eq with h | h
      · have := hmono _ _ hx hy h; omega
      · subst h; omega
    · rintro ⟨y, ⟨hyx, hy⟩, rfl⟩
      exact ⟨hmono _ _ hy hx hyx, (himg _).2 ⟨y, hy, rfl⟩⟩
  rw [key, Finset.card_image_of_injOn]
  intro a ha b hb hab
  simp only [below, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := hmono _ _ ha.2 hb.2 h; omega
  · have := hmono _ _ hb.2 ha.2 h; omega

lemma map_read (P Q : ℕ → Prop) (f : ℕ → ℕ)
    (hmono : ∀ a b, Q a → Q b → a < b → f a < f b)
    (himg : ∀ z, P z ↔ ∃ y, Q y ∧ f y = z) :
    OMA.S_oeis_a063909.read P 1 1 = mapValues f (OMA.S_oeis_a063909.read Q 1 1) := by
  funext n z; apply propext; unfold mapValues; simp only [read_iff]
  constructor
  · rintro ⟨hP, rfl⟩
    obtain ⟨y, hy, rfl⟩ := (himg z).1 hP
    exact ⟨y, ⟨hy, card_below_image P Q f hmono himg y hy⟩, rfl⟩
  · rintro ⟨y, ⟨hy, rfl⟩, rfl⟩
    exact ⟨(himg _).2 ⟨y, hy, rfl⟩, (card_below_image P Q f hmono himg y hy).symm⟩

lemma t_mod3 {p : ℕ} (h : target p) : p % 3 = 2 := by
  obtain ⟨hp, hq⟩ := h
  have h3 : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases h3 with h3 | h3 | h3
  · have h3' : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3'
    subst this; norm_num at hq
  · have hd : 3 ∣ 2*p-5 := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).1 hd
    have : p = 4 := by omega
    subst this; norm_num at hp
  · exact h3

lemma t_odd {p : ℕ} (h : target p) : p % 2 = 1 := by
  obtain ⟨hp, hq⟩ := h
  rcases hp.eq_two_or_odd with h2 | h2
  · subst h2; norm_num at hq
  · exact h2

lemma t_ge {p : ℕ} (h : target p) : 4 ≤ p := by
  have := h.2.two_le; omega

lemma t_mod7 {p : ℕ} (h : target p) : p % 7 ≠ 6 := by
  intro h7
  obtain ⟨hp, hq⟩ := h
  have hd : 7 ∣ 2*p-5 := by omega
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hq).1 hd
  have : p = 6 := by omega
  subst this; norm_num at hp

lemma cube (p : ℕ) (hp : p.Prime) (h3 : p % 3 = 2) (a : ZMod p) : ∃ y : ZMod p, y ^ 3 = a := by
  have := Fact.mk hp
  refine ⟨a ^ ((2*p-1)/3), ?_⟩
  rw [← pow_mul]
  have e1 : (2*p-1)/3*3 = p + (p-1) := by omega
  rw [e1, pow_add, ZMod.pow_card]
  have e2 : a * a ^ (p-1) = a ^ p := by
    rw [← pow_succ']; congr 1; have := hp.two_le; omega
  rw [e2, ZMod.pow_card]

lemma sol : Statement := by
  have hA : A = OMA.S_oeis_a063909.read target 1 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hA]; apply map_read
    · rintro a b ⟨-, p, hp, -⟩ ⟨-, p', hp', -⟩ hab; omega
    · intro z; constructor
      · intro h
        have := t_ge h
        refine ⟨2*z-5, ⟨h.2, z, by omega, h.1⟩, by omega⟩
      · rintro ⟨q, ⟨hq, p, hp, hpp⟩, rfl⟩
        have e : (q+5)/2 = p := by omega
        rw [e]; refine ⟨hpp, ?_⟩
        have e2 : 2*p-5 = q := by omega
        rw [e2]; exact hq
  · rw [hA]; apply map_read
    · intro a b _ _ hab; omega
    · intro z; constructor
      · intro h
        have h3 := t_mod3 h; have h2 := t_odd h
        refine ⟨z/6, ⟨?_, ?_⟩, by omega⟩
        · have e : 6*(z/6)+5 = z := by omega
          rw [e]; exact h.1
        · have e : 12*(z/6)+5 = 2*z-5 := by omega
          rw [e]; exact h.2
      · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
        refine ⟨h1, ?_⟩
        have e : 2*(6*k+5)-5 = 12*k+5 := by omega
        rw [e]; exact h2
  · rw [hA]; unfold selectPrimes oddInput; apply read_congr; intro x
    rw [occurs_read]; unfold a089255
    exact ⟨fun h => ⟨h.1, t_odd h, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  · rw [hA]; unfold selectPrimes; apply read_congr; intro x
    rw [occurs_map]; simp only [occurs_read]; unfold a119681
    constructor
    · intro h
      have := t_ge h; have := t_odd h
      refine ⟨h.1, x-2, ⟨by omega, ?_⟩, by omega⟩
      have e : 2*(x-2)-1 = 2*x-5 := by omega
      rw [e]; exact h.2
    · rintro ⟨hx, u, ⟨hu, hu2⟩, rfl⟩
      refine ⟨hx, ?_⟩
      have e : 2*(u+2)-5 = 2*u-1 := by omega
      rw [e]; exact hu2
  · rw [hA]; unfold selectPrimes; apply read_congr; intro x
    rw [occurs_map]; simp only [occurs_read]; unfold a005098
    constructor
    · intro h
      have := t_ge h; have := t_odd h
      refine ⟨h.1, (x-3)/2, ?_, by omega⟩
      have e : 4*((x-3)/2)+1 = 2*x-5 := by omega
      rw [e]; exact h.2
    · rintro ⟨hx, k, hk, rfl⟩
      refine ⟨hx, ?_⟩
      have e : 2*(2*k+3)-5 = 4*k+1 := by omega
      rw [e]; exact hk
  · rw [hA]; unfold selectPrimes; apply read_congr; intro x
    rw [occurs_map]; simp only [occurs_read]; unfold a002144
    constructor
    · intro h
      have := t_ge h; have := t_odd h
      exact ⟨h.1, 2*x-5, ⟨h.2, by omega⟩, by omega⟩
    · rintro ⟨hx, q, ⟨hq, hq4⟩, rfl⟩
      refine ⟨hx, ?_⟩
      have e : 2*((q+5)/2)-5 = q := by omega
      rw [e]; exact hq
  · rw [hA]; unfold intersect oddInput; apply read_congr; intro x
    simp only [occurs_read]; unfold a089255 a042988
    exact ⟨fun h => ⟨⟨t_odd h, h.2⟩, h.1, t_mod7 h⟩, fun h => ⟨h.2.1, h.1.2⟩⟩
  · rw [hA]; unfold intersect oddInput; apply read_congr; intro x
    simp only [occurs_read]; unfold a089255 a003627
    exact ⟨fun h => ⟨⟨h.1, t_mod3 h⟩, t_odd h, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
  · rw [hA]; unfold intersect oddInput; apply read_congr; intro x
    simp only [occurs_read]; unfold a089255 a007528
    refine ⟨fun h => ⟨⟨h.1, ?_⟩, t_odd h, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
    have := t_mod3 h; have := t_odd h; omega
  · intro a _
    rw [hA]; unfold intersect oddInput; apply read_congr; intro x
    simp only [occurs_read]; unfold a089255 cubePrimes
    exact ⟨fun h => ⟨⟨h.1, cube x h.1 (t_mod3 h) _⟩, t_odd h, h.2⟩, fun h => ⟨h.1.1, h.2.2⟩⟩

end OMA.W228

theorem OMA.solution : type_of% @OMA.S_oeis_a063909.main := OMA.W228.sol
