import OMAReductions.R_oeis_a272615_R1

namespace MersenneDigits

/-- In a sorted little-endian ternary expansion the zeroes, ones and twos each
form a single block. The two exponents are the positions where the value of a
digit first reaches one and two (or the end of the list). -/
private theorem ternary_blocks (ds : List ℕ) (bounded : ∀ d ∈ ds, d < 3)
    (sorted : ds.Pairwise (· ≤ ·)) :
    ∃ m t : ℕ, 2 * Nat.ofDigits 3 ds + 3^m + 3^t = 2 * 3^ds.length ∧
      ((∀ d ∈ ds, 1 ≤ d) → t = 0) ∧ ((∀ d ∈ ds, 2 ≤ d) → m = 0) := by
  induction ds with
  | nil => exact ⟨0, 0, by decide, fun _ => rfl, fun _ => rfl⟩
  | cons h ds ih =>
    obtain ⟨first, rest⟩ := List.pairwise_cons.mp sorted
    obtain ⟨m,t,eq,ones,twos⟩ := ih (fun d hd => bounded d (by simp [hd])) rest
    have hh := bounded h (List.mem_cons_self ..)
    have cases : h=0 ∨ h=1 ∨ h=2 := by omega
    rcases cases with rfl | rfl | rfl
    · refine ⟨m+1,t+1,?_,?_,?_⟩
      · simp only [Nat.ofDigits_cons, List.length_cons, pow_succ]; omega
      · intro h; have := h 0 (List.mem_cons_self ..); omega
      · intro h; have := h 0 (List.mem_cons_self ..); omega
    · have ht := ones first
      subst t
      refine ⟨m+1,0,?_,fun _ => rfl,?_⟩
      · simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_zero] at eq ⊢; omega
      · intro h; have := h 1 (List.mem_cons_self ..); omega
    · have hm := twos first
      have ht := ones (fun d hd => (by decide : 1 ≤ 2).trans (first d hd))
      subst m; subst t
      refine ⟨0,0,?_,fun _ => rfl,fun _ => rfl⟩
      simp only [Nat.ofDigits_cons, List.length_cons, pow_succ, pow_zero] at eq ⊢; omega

theorem ternary_equation (n : ℕ) (h : (Nat.digits 3 n).reverse.Pairwise (· ≥ ·)) :
    ∃ l m t : ℕ, 2*n + 3^m + 3^t = 2 * 3^l := by
  obtain ⟨m,t,eq,_⟩ := ternary_blocks (Nat.digits 3 n)
    (fun d hd => Nat.digits_lt_base (by decide) hd) (List.pairwise_reverse.mp h)
  exact ⟨_,m,t,by simpa only [Nat.ofDigits_digits] using eq⟩

structure Indices where
  a : ℕ
  l : ℕ
  m : ℕ
  t : ℕ
  deriving DecidableEq

private def reduced (x : Indices) (k : ℕ) : Indices :=
  ⟨x.a % k, x.l % k, x.m % k, x.t % k⟩

private def checks (d : ℕ) (x : Indices) : Bool :=
  (2^(8+x.a) + 3^x.m + 3^x.t) % d == (2*3^x.l + 2) % d

/-- Enumerate residues above one previously admissible residue class. -/
private def extensions (k s d : ℕ) (x : Indices) : List Indices :=
  (List.range s).flatMap fun i => (List.range s).flatMap fun j =>
    (List.range s).flatMap fun u => (List.range s).flatMap fun v =>
      let y := Indices.mk (x.a+k*i) (x.l+k*j) (x.m+k*u) (x.t+k*v)
      if checks d y then [y] else []

private theorem reaches (x : Indices) {k s d : ℕ} (hs : 0 < s)
    (h : checks d (reduced x (k*s)) = true) :
    reduced x (k*s) ∈ extensions k s d (reduced x k) := by
  unfold extensions
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨x.a/k%s,Nat.mod_lt _ hs,x.l/k%s,Nat.mod_lt _ hs,
    x.m/k%s,Nat.mod_lt _ hs,x.t/k%s,Nat.mod_lt _ hs,?_⟩
  have he : reduced x (k*s) = ⟨(reduced x k).a+k*(x.a/k%s), (reduced x k).l+k*(x.l/k%s),
      (reduced x k).m+k*(x.m/k%s), (reduced x k).t+k*(x.t/k%s)⟩ := by simp only [reduced, Nat.mod_mul]
  change reduced x (k*s) ∈ (if checks d _ then [_] else [])
  rw [← he, h]; simp

private theorem reduce_power (b offset k d : ℕ) (hk : 0 < k)
    (period : Nat.ModEq d (b^(offset+k)) (b^offset)) (n : ℕ) :
    Nat.ModEq d (b^(offset+n)) (b^(offset+n%k)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < k
    · rw [Nat.mod_eq_of_lt small]
    · have hn : n-k < n := by omega
      have hstep := period.mul_right (b^(n-k))
      rw [← pow_add, ← pow_add, show offset+k+(n-k) = offset+n by omega] at hstep
      have modEq : (n-k)%k = n%k := by
        have e : n-k+k = n := by omega
        calc (n-k)%k = (n-k+k)%k := (Nat.add_mod_right _ _).symm
             _ = n%k := by rw [e]
      exact hstep.trans (modEq ▸ ih (n-k) hn)

private theorem passes (x : Indices) {k d : ℕ} (hk : 0 < k)
    (p2 : Nat.ModEq d (2^(8+k)) (2^8)) (p3 : Nat.ModEq d (3^k) 1)
    (eq : 2^(8+x.a) + 3^x.m + 3^x.t = 2*3^x.l+2) :
    checks d (reduced x k) = true := by
  have h2 := reduce_power 2 8 k d hk p2 x.a
  have h3 (n : ℕ) : Nat.ModEq d (3^n) (3^(n%k)) := by
    simpa only [Nat.zero_add, pow_zero] using reduce_power 3 0 k d hk (by simpa using p3) n
  have hh : Nat.ModEq d (2^(8+x.a)+3^x.m+3^x.t) (2*3^x.l+2) := by rw [eq]
  have h := ((h2.add (h3 x.m)).add (h3 x.t)).symm.trans hh
  have result := h.trans (((h3 x.l).mul_left 2).add_right 2)
  exact beq_iff_eq.mpr result

private def extendList (k s d : ℕ) (xs : List Indices) : List Indices :=
  xs.flatMap (extensions k s d)

private theorem advance (x : Indices) (k s d : ℕ) (hs : 0 < s) (hk : 0 < k*s)
    (p2 : Nat.ModEq d (2^(8+k*s)) (2^8)) (p3 : Nat.ModEq d (3^(k*s)) 1)
    (eq : 2^(8+x.a) + 3^x.m + 3^x.t = 2*3^x.l+2) {xs : List Indices}
    (prev : reduced x k ∈ xs) : reduced x (k*s) ∈ extendList k s d xs :=
  List.mem_flatMap.mpr ⟨_,prev,reaches x hs (passes x hk p2 p3 eq)⟩

private def s0 : List Indices := [⟨0,0,0,0⟩]
private def s4 := extendList 1 4 80 s0
private def s8 := extendList 4 2 160 s4
private def s16 := extendList 8 2 5440 s8
private def s112 := extendList 16 7 17826880 s16
private def s448 := extendList 112 4 32017076480 s112

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000000 in
private theorem no_residues : s448 = [] := by decide +kernel

private theorem impossible (x : Indices) (eq : 2^(8+x.a)+3^x.m+3^x.t = 2*3^x.l+2) : False := by
  have start : reduced x 1 ∈ s0 := by simp [reduced, s0, Nat.mod_one]
  have a4 : reduced x 4 ∈ s4 := advance x 1 4 80 (by decide) (by decide) (by decide +kernel) (by decide +kernel) eq start
  have a8 : reduced x 8 ∈ s8 := advance x 4 2 160 (by decide) (by decide) (by decide +kernel) (by decide +kernel) eq a4
  have a16 : reduced x 16 ∈ s16 := advance x 8 2 5440 (by decide) (by decide) (by decide +kernel) (by decide +kernel) eq a8
  have a112 : reduced x 112 ∈ s112 := advance x 16 7 17826880 (by decide) (by decide) (by decide +kernel) (by decide +kernel) eq a16
  have a448 : reduced x 448 ∈ s448 := advance x 112 4 32017076480 (by decide) (by decide) (by decide +kernel) (by decide +kernel) eq a112
  rw [no_residues] at a448
  exact List.not_mem_nil a448

/-- All exponents from seven onward fail the ternary condition. -/
theorem no_ternary (a : ℕ) (ha : 7 ≤ a) :
    ¬ (Nat.digits 3 (2^a-1)).reverse.Pairwise (· ≥ ·) := by
  intro desc
  obtain ⟨l,m,t,h⟩ := ternary_equation _ desc
  apply impossible ⟨a-7,l,m,t⟩
  change 2^(8+(a-7))+3^m+3^t = 2*3^l+2
  rw [show 8+(a-7)=a+1 by omega, pow_succ]
  have hp : 0 < 2^a := Nat.pow_pos (by decide)
  omega

end MersenneDigits

theorem OMA.solution : OMA.R_oeis_a272615_R1.H1 := by
  intro a large h
  apply MersenneDigits.no_ternary a _ h.1
  by_contra! small
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ 6 by omega)
  omega
