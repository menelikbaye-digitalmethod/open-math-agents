import OMAStatements.S_mo_325829
-- Credit: @RGerhardt-Pressmind
open OMA.S_mo_325829
private theorem grid (n : ℕ) (hn : 0<n) (x : ℝ) (hx : 0≤x) (hx' : x≤n) :
    ∃ i : Fin n, (i:ℝ)≤x ∧ x≤(i:ℝ)+1 := by
  by_cases h : x=(n:ℝ)
  · subst x
    refine ⟨⟨n-1,by omega⟩,?_,?_⟩ <;> simp only [Fin.val_mk]
    all_goals rw [Nat.cast_sub (by omega : 1≤n)];push_cast;linarith
  · have hh : x<(n:ℝ) := lt_of_le_of_ne hx' h
    refine ⟨⟨⌊x⌋₊,(Nat.floor_lt hx).2 hh⟩, Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩

private theorem ident (a b : ℕ) (x : ℝ) (h1 : (a:ℝ)<x) (h2 : x<a+1)
    (h3 : (b:ℝ)<x) (h4 : x<b+1) : a=b := by
  have ab : (a:ℝ)<b+1 := by linarith
  have ba : (b:ℝ)<a+1 := by linarith
  exact_mod_cast (show a=b by have ab' : a<b+1 := by exact_mod_cast ab
                              have ba' : b<a+1 := by exact_mod_cast ba
                              omega)

theorem OMA.solution : type_of% @OMA.S_mo_325829.main := by
  refine ⟨?_,?_,?_⟩
  · intro n hn x y
    constructor
    · rintro ⟨hy,hyx,hx⟩
      obtain ⟨i,ix,xi⟩ := grid n hn x (hy.trans hyx) hx
      obtain ⟨j,jy,yj⟩ := grid n hn y hy (hyx.trans hx)
      by_cases ji : (j:ℕ)≤ i
      · by_cases fractions : y-(j:ℝ)≤x-i
        · exact ⟨i,j,by simp [tile,ji,tri]; exact ⟨by linarith,by linarith,by linarith⟩⟩
        · have neq : (i:ℕ)≠j := by intro e; have eq : (i:ℝ)=(j:ℝ) := by exact_mod_cast e
                                   apply fractions;linarith
          have lt : ¬(i:ℕ)≤j := by omega
          exact ⟨j,i,by simp [tile,lt,tri];exact ⟨by linarith,by linarith,by linarith⟩⟩
      · have lb : (i:ℕ)+1≤j := by omega
        have realb : (i:ℝ)+1≤j := by exact_mod_cast lb
        exact ⟨i,i,by simp [tile,tri];exact ⟨by linarith,by linarith,by linarith⟩⟩
    · rintro ⟨a,b,h⟩
      have ha : (a:ℝ)+1≤n := by exact_mod_cast (show a.val+1≤n from a.isLt)
      have hb : (b:ℝ)+1≤n := by exact_mod_cast (show b.val+1≤n from b.isLt)
      have ha0 : (0:ℝ)≤a := by positivity
      have hb0 : (0:ℝ)≤b := by positivity
      unfold tile at h
      split at h
      next hle => have ge : (b:ℝ)≤a := by exact_mod_cast hle
                  rcases h with ⟨h1,h2,h3⟩;exact ⟨by linarith,by linarith,by linarith⟩
      next hle => have hab : (a:ℕ)+1≤b := by omega
                  have ge : (a:ℝ)+1≤b := by exact_mod_cast hab
                  rcases h with ⟨h1,h2,h3⟩;exact ⟨by linarith,by linarith,by linarith⟩
  · intro n; simp [pow_two]
  · intro a b c d x y h k
    split at h <;> split at k <;> rcases h with ⟨h1,h2,h3⟩ <;> rcases k with ⟨k1,k2,k3⟩
    · exact ⟨ident a c x (by linarith) (by linarith) (by linarith) (by linarith),ident b d y (by linarith) (by linarith) (by linarith) (by linarith)⟩
    · have ax := ident a d x (by linarith) (by linarith) (by linarith) (by linarith)
      have by' := ident b c y (by linarith) (by linarith) (by linarith) (by linarith)
      subst d;subst c;linarith
    · have ax := ident b c x (by linarith) (by linarith) (by linarith) (by linarith)
      have by' := ident a d y (by linarith) (by linarith) (by linarith) (by linarith)
      subst c;subst d;linarith
    · exact ⟨ident a c y (by linarith) (by linarith) (by linarith) (by linarith),ident b d x (by linarith) (by linarith) (by linarith) (by linarith)⟩
