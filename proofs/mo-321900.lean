import OMAStatements.S_mo_321900
import Mathlib

private theorem split_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : V →ₗ[ℂ] V) (a : ℂ) (ha : a ≠ 0) (x : V)
    (hx : S (S x) = (a*a) • x) :
    ∃! p : V × V, x = p.1 + p.2 ∧ S p.1 = a • p.1 ∧ S p.2 = (-a) • p.2 := by
  let c : ℂ := (2*a)⁻¹
  have hc : c * a = 1/2 := by dsimp [c]; field_simp
  clear_value c
  have hc' : c * (a*a) = a * (c*a) := by ring
  have hac : a*c = 1/2 := by rw [mul_comm, hc]
  refine ⟨(c • (a • x + S x), c • (a • x - S x)), ?_, ?_⟩
  · dsimp
    refine ⟨?_, ?_, ?_⟩
    · simp only [smul_add, smul_sub, smul_smul, hc]
      module
    · simp only [map_smul, map_add, hx, smul_add, smul_smul, hc', hc, hac]
      module
    · simp only [map_smul, map_sub, hx, smul_sub, smul_smul, hc', hc, neg_mul, hac]
      module
  · rintro ⟨u,v⟩ ⟨rfl, hu, hv⟩
    dsimp at hu hv ⊢
    apply Prod.ext <;>
      simp only [map_add, hu, hv, smul_add, smul_sub, smul_smul, mul_neg, hc] <;> module

private theorem sq_comm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T R : V →ₗ[ℂ] V) (h : ∀ x, T (T x) = R x) (x : V) :
    R (T x) = T (R x) := by rw [← h x, ← h (T x)]

theorem OMA.solution : type_of% @OMA.S_mo_321900.main := by
  intro V _ _ T R hR
  constructor
  · rintro ⟨h, _⟩ x
    have hs (y : V) : T (T y) = R y := by rw [← hR (T (T y)), h]
    obtain ⟨⟨u,v⟩, ⟨hx, hu, hv⟩, huv⟩ :=
      split_pair R 1 one_ne_zero x (by simpa using hR x)
    simp only [one_smul, neg_smul] at hu hv
    obtain ⟨⟨a,b⟩, ⟨hab, ha, hb⟩, hab'⟩ :=
      split_pair T 1 one_ne_zero u (by simp [hs, hu])
    obtain ⟨⟨c,d⟩, ⟨hcd, hc, hd⟩, hcd'⟩ :=
      split_pair T Complex.I Complex.I_ne_zero v (by rw [hs, hv, ← pow_two, Complex.I_sq, neg_smul, one_smul])
    simp only [one_smul, neg_smul] at ha hb
    have parity (w : V) (k : ℂ) (hw : T w = k • w) : R w = (k*k) • w := by
      rw [← hs, hw, map_smul, hw, smul_smul]
    refine ⟨(a,b,c,d), ⟨?_, ha, hb, hc, hd, ?_, ?_, ?_, ?_⟩, ?_⟩
    · change x = a + b + c + d
      rw [hx, hab, hcd, add_assoc (a+b)]
    · simpa using parity a 1 (by simpa using ha)
    · simpa using parity b (-1) (by simpa using hb)
    · simpa [← pow_two, Complex.I_sq] using parity c Complex.I hc
    · simpa [← pow_two, Complex.I_sq] using parity d (-Complex.I) hd
    · rintro ⟨a',b',c',d'⟩ ⟨hx', ha', hb', hc', hd', ra', rb', rc', rd'⟩
      have hh : (a'+b',c'+d') = (u,v) := huv _ ⟨by simpa only [add_assoc] using hx',
        by simp [ra', rb'], by simp [rc', rd']⟩
      have he : (a',b') = (a,b) := hab' _ ⟨(congrArg Prod.fst hh).symm,
        by simpa using ha', by simpa using hb'⟩
      have hf : (c',d') = (c,d) := hcd' _ ⟨(congrArg Prod.snd hh).symm, hc', hd'⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hf
      rfl
  · intro h
    have hs (x : V) : T (T x) = R x := by
      obtain ⟨⟨a,b,c,d⟩, ⟨hx,ha,hb,hc,hd,ra,rb,rc,rd⟩, _⟩ := h x
      change x = a+b+c+d at hx
      change T a = a at ha
      change T b = -b at hb
      change T c = Complex.I • c at hc
      change T d = (-Complex.I) • d at hd
      change R a = a at ra
      change R b = b at rb
      change R c = -c at rc
      change R d = -d at rd
      have sc : T (T c) = -c := by
        calc
          T (T c) = Complex.I • T c := by conv_lhs => rw [hc, map_smul]
          _ = -c := by rw [hc, smul_smul, ← pow_two, Complex.I_sq, neg_smul, one_smul]
      have sd : T (T d) = -d := by
        calc
          T (T d) = (-Complex.I) • T d := by conv_lhs => rw [hd, map_smul]
          _ = -d := by rw [hd, smul_smul, ← pow_two, neg_sq, Complex.I_sq, neg_smul, one_smul]
      have sb : T (T b) = b := by
        calc
          T (T b) = -T b := by conv_lhs => rw [hb, map_neg]
          _ = b := by rw [hb, neg_neg]
      have sa : T (T a) = a := by rw [ha, ha]
      rw [hx]
      simp only [map_add, sa, sb, sc, sd, ra, rb, rc, rd]
    exact ⟨fun x => by rw [hs, hR], fun x => by rw [sq_comm T R hs, hs, hR]⟩
