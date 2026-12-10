/-! Part 1: digits 0/1 in base 3 (Szekeres set), `tern`, digit pair `h⁺ h⁻`. Core Lean only. -/

/-- `0 < b ^ n` (local, to be independent of Lean-version-specific names) -/
theorem pow_pos' {b : Nat} (n : Nat) (h : 0 < b) : 0 < b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih h

/-- read the binary digits of `n` in base 3 -/
def tern : Nat → Nat
  | 0 => 0
  | n+1 => 3 * tern ((n+1)/2) + (n+1)%2
decreasing_by omega

theorem tern_eq (n : Nat) : tern n = 3 * tern (n/2) + n%2 := by
  cases n with
  | zero => simp [tern]
  | succ n => rw [tern]

theorem tern_zero : tern 0 = 0 := by simp [tern]

/-- `x` has all base-3 digits in {0,1} -/
inductive IsB : Nat → Prop
  | zero : IsB 0
  | step {x : Nat} (b : Nat) : IsB x → b ≤ 1 → IsB (3 * x + b)

theorem IsB.inv {x : Nat} (h : IsB x) : x = 0 ∨ (x % 3 ≤ 1 ∧ IsB (x / 3)) := by
  cases h with
  | zero => exact Or.inl rfl
  | @step x b hx hb =>
    refine Or.inr ⟨by omega, ?_⟩
    have : (3 * x + b) / 3 = x := by omega
    rw [this]; exact hx

theorem IsB.of_digits {x : Nat} (h1 : x % 3 ≤ 1) (h2 : IsB (x / 3)) : IsB x := by
  have := IsB.step (x % 3) h2 h1
  have e : 3 * (x / 3) + x % 3 = x := by omega
  rwa [e] at this

theorem isB_tern (n : Nat) : IsB (tern n) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [tern_eq]
    cases n with
    | zero => simp [tern_zero]; exact IsB.zero
    | succ n => exact IsB.step _ (ih _ (by omega)) (by omega)

theorem tern_le (p : Nat) : ∀ n, n < 2^p → 2 * tern n + 1 ≤ 3^p := by
  induction p with
  | zero => intro n hn; have : n = 0 := by simp at hn; omega
            subst this; simp [tern_zero]
  | succ p ih =>
    intro n hn
    have h1 := ih (n/2) (by rw [Nat.pow_succ] at hn; omega)
    rw [tern_eq, Nat.pow_succ]; omega

theorem tern_lt_of_lt : ∀ a b : Nat, a < b → tern a < tern b := by
  intro a b
  induction b using Nat.strongRecOn generalizing a with
  | _ b ih =>
    intro hab
    rw [tern_eq a, tern_eq b]
    by_cases h : a / 2 < b / 2
    · have := ih (b/2) (by omega) (a/2) h
      omega
    · have : a / 2 = b / 2 := by omega
      rw [this]; omega

theorem tern_inj {a b : Nat} (h : tern a = tern b) : a = b := by
  rcases Nat.lt_trichotomy a b with h' | h' | h'
  · have := tern_lt_of_lt _ _ h'; omega
  · exact h'
  · have := tern_lt_of_lt _ _ h'; omega

theorem tern_concat (p : Nat) : ∀ q j, j < 2^p → tern (q * 2^p + j) = 3^p * tern q + tern j := by
  induction p with
  | zero => intro q j hj; have : j = 0 := by simp at hj; omega
            subst this; simp [tern_zero]
  | succ p ih =>
    intro q j hj
    rw [Nat.pow_succ] at hj ⊢
    have e1 : (q * (2^p*2) + j) / 2 = q * 2^p + j/2 := by
      have : q * (2^p*2) = 2 * (q*2^p) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      omega
    have e2 : (q * (2^p*2) + j) % 2 = j % 2 := by
      have : q * (2^p*2) = 2 * (q*2^p) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      omega
    rw [tern_eq (q * (2^p*2) + j), e1, e2, ih q (j/2) (by omega), tern_eq j]
    have h3 : 3^(p+1)*tern q = 3*(3^p*tern q) := by rw [Nat.pow_succ, Nat.mul_comm (3^p) 3, Nat.mul_assoc]
    rw [Nat.mul_add]; omega

/-! Part 2 -/

theorem IsB.digit {x : Nat} (h : IsB x) : x % 3 ≤ 1 ∧ IsB (x / 3) := by
  rcases h.inv with h0 | h1
  · subst h0; exact ⟨by omega, IsB.zero⟩
  · exact h1

theorem IsB.surj {x : Nat} (h : IsB x) : ∃ n, tern n = x := by
  induction h with
  | zero => exact ⟨0, tern_zero⟩
  | @step x b hx hb ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨2*n+b, ?_⟩
    rw [tern_eq (2*n+b)]
    have h1 : (2*n+b)/2 = n := by omega
    have h2 : (2*n+b)%2 = b := by omega
    rw [h1, h2, hn]

theorem tern_pow (p : Nat) : tern (2^p) = 3^p := by
  have := tern_concat p 1 0 (pow_pos' p (by decide))
  have t1 : tern 1 = 1 := by rw [tern_eq]; simp [tern_zero]
  simpa [tern_zero, t1] using this

theorem tern_pow_sub (p : Nat) : 2 * tern (2^p - 1) + 1 = 3^p := by
  induction p with
  | zero => simp [tern_zero]
  | succ p ih =>
    have hp : 0 < 2^p := pow_pos' p (by decide)
    rw [tern_eq (2^(p+1) - 1), Nat.pow_succ, Nat.pow_succ]
    have h1 : (2^p*2 - 1)/2 = 2^p - 1 := by omega
    have h2 : (2^p*2 - 1)%2 = 1 := by omega
    rw [h1, h2]; omega

/-- elements of `B` below `3^p` are `tern n` with `n < 2^p`, and satisfy `2x+1 ≤ 3^p` -/
theorem isB_surj_lt {x p : Nat} (h : IsB x) (hx : x < 3^p) : ∃ n, n < 2^p ∧ tern n = x := by
  obtain ⟨n, hn⟩ := h.surj
  refine ⟨n, ?_, hn⟩
  refine Nat.lt_of_not_le ?_
  intro hc
  have : tern (2^p) ≤ tern n := by
    rcases Nat.eq_or_lt_of_le hc with h' | h'
    · rw [h']; exact Nat.le_refl _
    · exact Nat.le_of_lt (tern_lt_of_lt _ _ h')
  rw [tern_pow] at this; omega

theorem isB_bound {x p : Nat} (h : IsB x) (hx : x < 3^p) : 2 * x + 1 ≤ 3^p := by
  obtain ⟨n, hn, e⟩ := isB_surj_lt h hx
  subst e; exact tern_le p n hn

theorem B3free_a : ∀ s x y z : Nat, x + y + z = s → IsB x → IsB y → IsB z → x + z = 2 * y →
    x = y ∧ z = y := by
  intro s
  induction s using Nat.strongRecOn with
  | _ s ih =>
    intro x y z hs hx hy hz h
    obtain ⟨hx1, hx2⟩ := hx.digit
    obtain ⟨hy1, hy2⟩ := hy.digit
    obtain ⟨hz1, hz2⟩ := hz.digit
    have e : x / 3 + z / 3 = 2 * (y / 3) := by omega
    have e2 : x % 3 + z % 3 = 2 * (y % 3) := by omega
    by_cases h0 : x + y + z = 0
    · omega
    · have := ih (x/3 + y/3 + z/3) (by omega) (x/3) (y/3) (z/3) rfl hx2 hy2 hz2 e
      omega

theorem B3free_b {k ρ ρ' σ : Nat} (h1 : IsB ρ) (h2 : IsB ρ') (h3 : IsB σ)
    (l1 : ρ < 3^k) (l2 : ρ' < 3^k) (l3 : σ < 3^k) (s : Int)
    (e : (ρ : Int) + ρ' = 2 * σ + (3^k : Nat) * s) : ρ = σ ∧ ρ' = σ := by
  have b1 := isB_bound h1 l1
  have b2 := isB_bound h2 l2
  have b3 := isB_bound h3 l3
  have hs : s = 0 := by
    have hU : (0:Int) < ((3^k : Nat) : Int) := by exact_mod_cast pow_pos' k (by decide)
    rcases Int.lt_trichotomy s 0 with hl | hl | hl
    · exfalso
      have : ((3^k : Nat) : Int) * s ≤ ((3^k : Nat) : Int) * (-1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hU)
      omega
    · exact hl
    · exfalso
      have : ((3^k : Nat) : Int) * 1 ≤ ((3^k : Nat) : Int) * s :=
        Int.mul_le_mul_of_nonneg_left (by omega) (Int.le_of_lt hU)
      omega
  subst hs
  have := B3free_a _ ρ σ ρ' rfl h1 h3 h2 (by omega)
  omega

/-! digit pair -/
def plus : Nat → Nat
  | 0 => 0
  | n+1 => (if (n+1) % 3 = 0 then 0 else 1) + 3 * plus ((n+1)/3)
decreasing_by omega

def minus : Nat → Nat
  | 0 => 0
  | n+1 => (if (n+1) % 3 = 1 then 1 else 0) + 3 * minus ((n+1)/3)
decreasing_by omega

theorem plus_eq (h : Nat) : plus h = (if h % 3 = 0 then 0 else 1) + 3 * plus (h/3) := by
  cases h with
  | zero => simp [plus]
  | succ n => rw [plus]

theorem minus_eq (h : Nat) : minus h = (if h % 3 = 1 then 1 else 0) + 3 * minus (h/3) := by
  cases h with
  | zero => simp [minus]
  | succ n => rw [minus]

theorem pair_i : ∀ h, 2 * plus h = h + minus h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    rw [plus_eq h, minus_eq h]
    by_cases h0 : h = 0
    · subst h0; simp [plus, minus]
    · have := ih (h/3) (by omega)
      split <;> split <;> omega

theorem minus_le_plus : ∀ h, minus h ≤ plus h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    rw [plus_eq h, minus_eq h]
    by_cases h0 : h = 0
    · subst h0; simp [plus, minus]
    · have := ih (h/3) (by omega)
      split <;> split <;> omega

theorem plus_le (h : Nat) : plus h ≤ h := by
  have := pair_i h; have := minus_le_plus h; omega

theorem IsB.step' {x b : Nat} (h : IsB x) (hb : b ≤ 1) : IsB (b + 3 * x) := by
  rw [Nat.add_comm]; exact IsB.step b h hb

theorem isB_plus : ∀ h, IsB (plus h) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    rw [plus_eq h]
    by_cases h0 : h = 0
    · subst h0; simp [plus]; exact IsB.zero
    · have := ih (h/3) (by omega)
      split
      · exact IsB.step' this (by omega)
      · exact IsB.step' this (by omega)

theorem isB_minus : ∀ h, IsB (minus h) := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    rw [minus_eq h]
    by_cases h0 : h = 0
    · subst h0; simp [minus]; exact IsB.zero
    · have := ih (h/3) (by omega)
      split
      · exact IsB.step' this (by omega)
      · exact IsB.step' this (by omega)

theorem plus_of_isB {h : Nat} (hb : IsB h) : plus h = h ∧ minus h = h := by
  induction hb with
  | zero => simp [plus, minus]
  | @step x b hx hb ih =>
    have e1 : (3*x+b)/3 = x := by omega
    have e2 : (3*x+b)%3 = b := by omega
    rw [plus_eq (3*x+b), minus_eq (3*x+b), e1, e2, ih.1, ih.2]
    refine ⟨?_, ?_⟩ <;> (split <;> omega)

theorem isB_of_plus_eq_minus : ∀ h, plus h = minus h → IsB h := by
  intro h
  induction h using Nat.strongRecOn with
  | _ h ih =>
    intro he
    by_cases h0 : h = 0
    · subst h0; exact IsB.zero
    · have p := plus_eq h
      have m := minus_eq h
      have q := ih (h/3) (by omega)
      have l := minus_le_plus (h/3)
      have : h % 3 ≤ 1 ∧ plus (h/3) = minus (h/3) := by
        split at p <;> split at m <;> omega
      exact IsB.of_digits this.1 (q this.2)

theorem plus_eq_minus_iff (h : Nat) : plus h = minus h ↔ IsB h :=
  ⟨isB_of_plus_eq_minus h, fun hb => by rw [(plus_of_isB hb).1, (plus_of_isB hb).2]⟩

/-! ν₂, b, and b n = tern n -/
def nu2 : Nat → Nat
  | 0 => 0
  | n+1 => if (n+1) % 2 = 0 then nu2 ((n+1)/2) + 1 else 0
decreasing_by omega

theorem nu2_eq (n : Nat) (hn : n ≠ 0) : nu2 n = if n % 2 = 0 then nu2 (n/2) + 1 else 0 := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => rw [nu2]

def bsum : Nat → Nat
  | 0 => 0
  | n+1 => bsum n + (3 ^ nu2 (n+1) + 1) / 2

theorem nu2_decomp : ∀ n, n ≠ 0 → ∃ a, n = a * 2^(nu2 n + 1) + 2^(nu2 n) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    rw [nu2_eq n hn]
    by_cases h2 : n % 2 = 0
    · simp only [h2, if_true]
      obtain ⟨a, ha⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨a, ?_⟩
      generalize nu2 (n/2) = V at ha ⊢
      have e : 2^(V+1) = 2^V*2 := Nat.pow_succ ..
      have e' : 2^(V+1+1) = 2^(V+1)*2 := Nat.pow_succ ..
      have key : a*(2^(V+1)*2) = 2*(a*2^(V+1)) := by rw [← Nat.mul_assoc, Nat.mul_comm]
      rw [e']
      omega
    · simp only [h2, if_false]
      exact ⟨n/2, by simp; omega⟩

theorem tern_step (n : Nat) (hn : 1 ≤ n) : tern n = tern (n-1) + (3 ^ nu2 n + 1) / 2 := by
  obtain ⟨a, ha⟩ := nu2_decomp n (by omega)
  generalize hv : nu2 n = v at ha ⊢
  have hp : 0 < 2^v := pow_pos' v (by decide)
  have hp3 : 0 < 3^v := pow_pos' v (by decide)
  have h1 : n = a * 2^(v+1) + 2^v := ha
  have h2 : n - 1 = a * 2^(v+1) + (2^v - 1) := by omega
  have hlt : 2^v < 2^(v+1) := by rw [Nat.pow_succ]; omega
  have hlt2 : 2^v - 1 < 2^(v+1) := by omega
  have t1 := tern_concat (v+1) a (2^v) hlt
  have t2 := tern_concat (v+1) a (2^v - 1) hlt2
  have t3 := tern_pow v
  have t4 := tern_pow_sub v
  rw [h2, t2, h1, t1, t3]
  omega

theorem bsum_eq_tern : ∀ n, bsum n = tern n := by
  intro n
  induction n with
  | zero => simp [bsum, tern_zero]
  | succ n ih =>
    rw [bsum, ih, tern_step (n+1) (by omega)]
    simp

/-! Part 3: abstract greedy layer -/

/-- `T` is the greedy 3-AP-free sequence `1, 1+d, …` (indices start at 1).
For `n ≥ 2`, `T (n+1)` is the least `k > T n` that is not of the form `2 T j - T i`, `i<j≤n`
(`k` exceeds all earlier terms, so this is exactly "no 3-term AP among `T 1..T n, k`"). -/
def Greedy (d : Nat) (T : Nat → Nat) : Prop :=
  T 1 = 1 ∧ T 2 = 1 + d ∧ ∀ n, 2 ≤ n → T n < T (n+1) ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ n → T (n+1) + T i ≠ 2 * T j) ∧
    (∀ k, T n < k → k < T (n+1) → ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ k + T i = 2 * T j)

/-- two greedy sequences coincide -/
theorem greedy_unique {d : Nat} {T F : Nat → Nat} (hT : Greedy d T) (hF : Greedy d F) :
    ∀ n, 1 ≤ n → T n = F n := by
  obtain ⟨t1, t2, tg⟩ := hT
  obtain ⟨f1, f2, fg⟩ := hF
  have key : ∀ n, 2 ≤ n → (∀ i, 1 ≤ i → i ≤ n → T i = F i) → T (n+1) = F (n+1) := by
    intro n hn ih
    obtain ⟨tlt, tadm, tmin⟩ := tg n hn
    obtain ⟨flt, fadm, fmin⟩ := fg n hn
    have hTn := ih n (by omega) (Nat.le_refl _)
    rcases Nat.lt_trichotomy (T (n+1)) (F (n+1)) with h | h | h
    · exfalso
      obtain ⟨i, j, hi, hij, hjn, e⟩ := fmin (T (n+1)) (by omega) h
      have := tadm i j hi hij hjn
      rw [ih i hi (by omega), ih j (by omega) hjn] at this
      omega
    · exact h
    · exfalso
      obtain ⟨i, j, hi, hij, hjn, e⟩ := tmin (F (n+1)) (by omega) h
      have := fadm i j hi hij hjn
      rw [← ih i hi (by omega), ← ih j (by omega) hjn] at this
      omega
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; omega
    · by_cases h2 : n = 2
      · subst h2; omega
      · have := key (n-1) (by omega) (fun i hi hin => ih i (by omega) hi)
        have e : n - 1 + 1 = n := by omega
        rwa [e] at this

/-- Hypotheses under which `F` (indexed from `1`) is the greedy sequence. -/
theorem greedy_of_X (X : Nat → Prop) (d : Nat) (hd : 1 ≤ d) (F : Nat → Nat)
    (hinc : ∀ n, 1 ≤ n → F n < F (n+1))
    (hX : ∀ n, 1 ≤ n → 1 ≤ F n ∧ X (F n - 1))
    (hF1 : F 1 = 1) (hF2 : F 2 = 1 + d)
    (hImg : ∀ x, X x → ∃ n, 1 ≤ n ∧ F n = 1 + x)
    (hfree : ∀ x y z, X x → X y → X z → x + z = 2 * y → x = y ∧ z = y)
    (hcover : ∀ x, d < x → ¬ X x → ∃ y z, X y ∧ X z ∧ z < y ∧ x + z = 2 * y) :
    Greedy d F := by
  have strict : ∀ i j, 1 ≤ i → i < j → F i < F j := by
    intro i j hi hij
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases h : i < j
      · have := ih h; have := hinc j (by omega); omega
      · have : i = j := by omega
        subst this; exact hinc i hi
  have strict_le : ∀ i j, 1 ≤ i → i ≤ j → F i ≤ F j := by
    intro i j hi hij
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]; exact Nat.le_refl _
    · exact Nat.le_of_lt (strict i j hi h)
  refine ⟨hF1, hF2, ?_⟩
  intro n hn
  refine ⟨hinc n (by omega), ?_, ?_⟩
  · intro i j hi hij hjn e
    have a1 := (hX (n+1) (by omega)).2
    have a2 := (hX i hi).2
    have a3 := (hX j (by omega)).2
    have b1 := (hX (n+1) (by omega)).1
    have b2 := (hX i hi).1
    have b3 := (hX j (by omega)).1
    have := hfree (F (n+1) - 1) (F j - 1) (F i - 1) a1 a3 a2 (by omega)
    have s1 := strict j (n+1) (by omega) (by omega)
    omega
  · intro k hk1 hk2
    have hF2n : F 2 ≤ F n := strict_le 2 n (by omega) hn
    have hnX : ¬ X (k - 1) := by
      intro hx
      obtain ⟨m, hm, e⟩ := hImg _ hx
      have b := (hX n (by omega)).1
      rcases Nat.lt_or_ge m (n+1) with h | h
      · have := strict_le m n hm (by omega); omega
      · have := strict_le (n+1) m (by omega) h; omega
    obtain ⟨y, z, hy, hz, hzy, e⟩ := hcover (k-1) (by omega) hnX
    obtain ⟨j, hj, ej⟩ := hImg y hy
    obtain ⟨i, hi, ei⟩ := hImg z hz
    have hij : i < j := by
      rcases Nat.lt_or_ge i j with h | h
      · exact h
      · have := strict_le j i hj h; omega
    have hjn : j ≤ n := by
      rcases Nat.lt_or_ge n j with h | h
      · have := strict_le (n+1) j (by omega) h; omega
      · exact h
    exact ⟨i, j, hi, hij, hjn, by omega⟩

/-! Part 4: the finite set `A`, `X = A + N·B`, and its properties (generic in a configuration) -/

/-- Data describing `A` through `a = c*U + ρ` (`ρ ∈ B`, `ρ < U`) with allowed digit `c`. -/
structure Cfg where
  M : Nat
  dm : Nat
  al : Nat → Nat → Prop

def Cfg.InA (C : Cfg) (U a : Nat) : Prop :=
  ∃ c ρ, IsB ρ ∧ ρ < U ∧ a = c * U + ρ ∧ C.al ρ c

def Cfg.InX (C : Cfg) (U x : Nat) : Prop :=
  ∃ α β, C.InA U α ∧ IsB β ∧ x = α + C.M * U * β

structure Cfg.Good (C : Cfg) : Prop where
  dm_pos : 1 ≤ C.dm
  dm_lt : C.dm < C.M
  al_lt : ∀ ρ c, C.al ρ c → c < C.M
  al_zero : C.al 0 0
  al_d : C.al 0 C.dm
  al_ge : ∀ ρ c, C.al ρ c → ¬ (c = 0 ∧ ρ = 0) → C.dm ≤ c
  al_free : ∀ ρ c1 c2 c3 (s : Int), C.al ρ c1 → C.al ρ c2 → C.al ρ c3 →
    (c1 : Int) + c3 = 2 * c2 + C.M * s → c1 = c2 ∧ c3 = c2

section
variable {C : Cfg} {U : Nat}

theorem Cfg.InA.lt (G : C.Good) (hU : 0 < U) {a : Nat} (h : C.InA U a) : a < C.M * U := by
  obtain ⟨c, ρ, hρ, hρU, rfl, hal⟩ := h
  have := G.al_lt ρ c hal
  have h2 : (c+1) * U ≤ C.M * U := Nat.mul_le_mul_right U this
  rw [Nat.add_mul] at h2
  omega

theorem Cfg.InA.zero (G : C.Good) (hU : 0 < U) : C.InA U 0 :=
  ⟨0, 0, IsB.zero, hU, by simp, G.al_zero⟩

theorem Cfg.InA.d (G : C.Good) (hU : 0 < U) : C.InA U (C.dm * U) :=
  ⟨C.dm, 0, IsB.zero, hU, by simp, G.al_d⟩

theorem Cfg.InA.ge (G : C.Good) {a : Nat} (h : C.InA U a) (h0 : a ≠ 0) : C.dm * U ≤ a := by
  obtain ⟨c, ρ, hρ, hρU, rfl, hal⟩ := h
  have hne : ¬ (c = 0 ∧ ρ = 0) := by
    intro ⟨h1, h2⟩; subst h1; subst h2; simp at h0
  have := G.al_ge ρ c hal hne
  have h2 : C.dm * U ≤ c * U := Nat.mul_le_mul_right U this
  omega

/-- no progressions modulo `N = M·U` -/
theorem Cfg.modfree (G : C.Good) (k : Nat) (hk : U = 3^k) {a b c' : Nat}
    (ha : C.InA U a) (hb : C.InA U b) (hc : C.InA U c') (s : Int)
    (e : (a : Int) + c' = 2 * b + ((C.M * U : Nat) : Int) * s) : a = b ∧ c' = b := by
  have hUpos : 0 < U := by rw [hk]; exact pow_pos' k (by decide)
  obtain ⟨c1, ρ1, h1, l1, rfl, al1⟩ := ha
  obtain ⟨c2, ρ2, h2, l2, rfl, al2⟩ := hb
  obtain ⟨c3, ρ3, h3, l3, rfl, al3⟩ := hc
  -- reduce modulo U
  have e' : ((ρ1 : Int) + ρ3) = 2 * ρ2 + ((3^k : Nat) : Int) * (C.M * s + 2 * c2 - c1 - c3) := by
    rw [← hk]
    push_cast at e ⊢
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at e ⊢
    omega
  have r := B3free_b (k := k) h1 h3 h2 (hk ▸ l1) (hk ▸ l3) (hk ▸ l2) _ e'
  obtain ⟨r1, r3⟩ := r
  subst r1; subst r3
  -- now ρ1 = ρ2 = ρ3
  have hc : ((c1 : Int) + c3) * U = (2 * c2 + C.M * s) * U := by
    push_cast at e
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at e ⊢
    omega
  have hc2 := Int.eq_of_mul_eq_mul_right (by omega) hc
  have := G.al_free _ c1 c2 c3 s al1 al2 al3 hc2
  obtain ⟨x1, x3⟩ := this
  subst x1; subst x3
  exact ⟨rfl, rfl⟩
end

/-! Part 5: `X` is 3-AP-free, and every integer above `d` outside `X` is covered -/

theorem divmod_unique {α N β : Nat} (hN : 0 < N) (h : α < N) :
    (α + N * β) % N = α ∧ (α + N * β) / N = β := by
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt h
  · rw [Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt h]; simp

section
variable {C : Cfg} {U : Nat}

theorem Cfg.InX.iff (G : C.Good) (hU : 0 < U) {l Γ : Nat} (hl : l < C.M * U) :
    C.InX U (l + C.M * U * Γ) ↔ C.InA U l ∧ IsB Γ := by
  have hN : 0 < C.M * U := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  constructor
  · rintro ⟨α, β, hα, hβ, e⟩
    have h1 := divmod_unique (β := β) hN (hα.lt G hU)
    have h2 := divmod_unique (β := Γ) hN hl
    rw [e] at h2
    rw [h1.1, h1.2] at h2
    obtain ⟨a1, a2⟩ := h2
    subst a1; subst a2
    exact ⟨hα, hβ⟩
  · rintro ⟨h1, h2⟩; exact ⟨l, Γ, h1, h2, rfl⟩

theorem Cfg.free (G : C.Good) (k : Nat) (hk : U = 3^k) {x y z : Nat}
    (hx : C.InX U x) (hy : C.InX U y) (hz : C.InX U z) (e : x + z = 2 * y) : x = y ∧ z = y := by
  obtain ⟨a1, b1, ha1, hb1, rfl⟩ := hx
  obtain ⟨a2, b2, ha2, hb2, rfl⟩ := hy
  obtain ⟨a3, b3, ha3, hb3, rfl⟩ := hz
  have e1 : (a1 : Int) + a3 = 2 * a2 + ((C.M * U : Nat) : Int) * (2 * b2 - b1 - b3) := by
    push_cast at e ⊢
    have e' : ((a1 + C.M * U * b1 + (a3 + C.M * U * b3) : Nat) : Int) = ((2 * (a2 + C.M * U * b2) : Nat) : Int) := by
      rw [e]
    push_cast at e'
    simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.mul_assoc, Int.mul_comm,
      Int.mul_left_comm] at e' ⊢
    omega
  obtain ⟨r1, r3⟩ := Cfg.modfree G k hk ha1 ha2 ha3 _ e1
  subst r1; subst r3
  have hU : 0 < U := by rw [hk]; exact pow_pos' k (by decide)
  have hN : 0 < C.M * U := Nat.mul_pos (by have := G.dm_pos; have := G.dm_lt; omega) hU
  have : C.M * U * b1 + C.M * U * b3 = 2 * (C.M * U * b2) := by omega
  have e2 : b1 + b3 = 2 * b2 := by
    rw [← Nat.mul_add, Nat.mul_left_comm] at this
    have := Nat.eq_of_mul_eq_mul_left hN (by rw [Nat.mul_add, Nat.mul_left_comm]; omega : C.M * U * (b1 + b3) = C.M * U * (2 * b2))
    exact this
  have := B3free_a _ b1 b2 b3 rfl hb1 hb2 hb3 e2
  obtain ⟨q1, q3⟩ := this
  subst q1; subst q3
  exact ⟨rfl, rfl⟩

theorem Cfg.InX.zero (G : C.Good) (hU : 0 < U) : C.InX U 0 :=
  ⟨0, 0, Cfg.InA.zero G hU, IsB.zero, by simp⟩

theorem Cfg.InX.d (G : C.Good) (hU : 0 < U) : C.InX U (C.dm * U) :=
  ⟨C.dm * U, 0, Cfg.InA.d G hU, IsB.zero, by simp⟩

theorem Cfg.InX.ge (G : C.Good) (hU : 0 < U) {x : Nat} (h : C.InX U x) (h0 : x ≠ 0) : C.dm * U ≤ x := by
  obtain ⟨α, β, hα, hβ, rfl⟩ := h
  by_cases hb : β = 0
  · subst hb; simp at h0 ⊢; exact hα.ge G (by simpa using h0)
  · have hN : C.dm * U < C.M * U := Nat.mul_lt_mul_of_pos_right G.dm_lt hU
    have : C.M * U ≤ C.M * U * β := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- covering hypothesis on `A` (verified for the two parities below) -/
def Cfg.Cover (C : Cfg) (U : Nat) : Prop :=
  ∀ l, l < C.M * U → ¬ C.InA U l → ∃ yA zA t, C.InA U yA ∧ C.InA U zA ∧ zA < yA ∧
    2 * yA = zA + l + t * (C.M * U) ∧ t ≤ 1 ∧ (t = 1 → l < C.dm * U)

theorem pair_mul (N h : Nat) : 2 * (N * plus h) = N * h + N * minus h := by
  rw [← Nat.mul_add, ← pair_i, Nat.mul_left_comm]

theorem Cfg.Xcover (G : C.Good) (hU : 0 < U) (hc : C.Cover U) {x : Nat} (hx : C.dm * U < x)
    (hnx : ¬ C.InX U x) : ∃ y z, C.InX U y ∧ C.InX U z ∧ z < y ∧ x + z = 2 * y := by
  have hN : 0 < C.M * U := Nat.mul_pos (by have := G.dm_pos; have := G.dm_lt; omega) hU
  obtain ⟨l, hl_def⟩ : ∃ l, l = x % (C.M * U) := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ_def⟩ : ∃ Γ, Γ = x / (C.M * U) := ⟨_, rfl⟩
  have hx' : x = l + C.M * U * Γ := by
    rw [hl_def, hΓ_def]; exact (Nat.mod_add_div x (C.M * U)).symm
  have hl : l < C.M * U := by rw [hl_def]; exact Nat.mod_lt _ hN
  by_cases hlA : C.InA U l
  · have hΓ : ¬ IsB Γ := fun hb => hnx (by rw [hx']; exact (Cfg.InX.iff G hU hl).2 ⟨hlA, hb⟩)
    have p := pair_mul (C.M * U) Γ
    have hlt : minus Γ < plus Γ := by
      have := minus_le_plus Γ
      have : plus Γ ≠ minus Γ := fun h => hΓ ((plus_eq_minus_iff Γ).1 h)
      omega
    refine ⟨l + C.M * U * plus Γ, l + C.M * U * minus Γ, ⟨l, plus Γ, hlA, isB_plus _, rfl⟩,
      ⟨l, minus Γ, hlA, isB_minus _, rfl⟩, ?_, ?_⟩
    · have := Nat.mul_lt_mul_of_pos_left hlt hN
      omega
    · omega
  · obtain ⟨yA, zA, t, hy, hz, hzy, e, ht, htl⟩ := hc l hl hlA
    rw [Nat.mul_comm t (C.M * U)] at e
    have hΓt : t ≤ Γ := by
      rcases Nat.lt_or_ge Γ t with h | h
      · exfalso
        have : t = 1 := by omega
        have hg : Γ = 0 := by omega
        have := htl this
        rw [hg] at hx'
        omega
      · exact h
    obtain ⟨x0, hx0⟩ : ∃ x0, Γ = x0 + t := ⟨Γ - t, by omega⟩
    have p := pair_mul (C.M * U) x0
    refine ⟨yA + C.M * U * plus x0, zA + C.M * U * minus x0, ⟨yA, plus x0, hy, isB_plus _, rfl⟩,
      ⟨zA, minus x0, hz, isB_minus _, rfl⟩, ?_, ?_⟩
    · have := minus_le_plus x0
      have := Nat.mul_le_mul_left (C.M * U) this
      omega
    · rw [hx0, Nat.mul_add] at hx'
      omega
end

/-! Part 6: the two concrete configurations (m even / m odd), `Good` and `Cover` -/

def cfgE : Cfg := ⟨3, 1, fun ρ c => (ρ = 0 ∧ (c = 0 ∨ c = 1)) ∨ (ρ ≠ 0 ∧ (c = 1 ∨ c = 2))⟩
def cfgO : Cfg := ⟨9, 2, fun ρ c => (ρ = 0 ∧ (c = 0 ∨ c = 2 ∨ c = 3 ∨ c = 5)) ∨
  (ρ ≠ 0 ∧ (c = 2 ∨ c = 3 ∨ c = 5 ∨ c = 6))⟩

macro "alE" : tactic => `(tactic| (dsimp only [cfgE]; omega))
macro "alO" : tactic => `(tactic| (dsimp only [cfgO]; omega))
macro "finE" : tactic => `(tactic| first | (dsimp only [cfgE]; omega) | omega)
macro "finO" : tactic => `(tactic| first | (dsimp only [cfgO]; omega) | omega)

theorem Cfg.InA.mk (C : Cfg) {U ρ c : Nat} (hρ : IsB ρ) (hl : ρ < U) (h : C.al ρ c) :
    C.InA U (c * U + ρ) := ⟨c, ρ, hρ, hl, rfl, h⟩

theorem cfgE_good : cfgE.Good where
  dm_pos := by simp [cfgE]
  dm_lt := by simp [cfgE]
  al_lt := by intro ρ c h; simp only [cfgE] at h ⊢; omega
  al_zero := by simp [cfgE]
  al_d := by simp [cfgE]
  al_ge := by intro ρ c h h0; simp only [cfgE] at h ⊢; omega
  al_free := by
    intro ρ c1 c2 c3 s h1 h2 h3 e
    simp only [cfgE] at h1 h2 h3 e
    omega

theorem cfgO_good : cfgO.Good where
  dm_pos := by simp [cfgO]
  dm_lt := by simp [cfgO]
  al_lt := by intro ρ c h; simp only [cfgO] at h ⊢; omega
  al_zero := by simp [cfgO]
  al_d := by simp [cfgO]
  al_ge := by intro ρ c h h0; simp only [cfgO] at h ⊢; omega
  al_free := by
    intro ρ c1 c2 c3 s h1 h2 h3 e
    simp only [cfgO] at h1 h2 h3 e
    omega

/-! Part 7: covering tables -/

theorem decomp_c (U l M : Nat) (hU : 0 < U) (hl : l < M * U) :
    ∃ c r, l = c * U + r ∧ r < U ∧ c < M := by
  refine ⟨l / U, l % U, ?_, Nat.mod_lt _ hU, ?_⟩
  · have := Nat.div_add_mod l U
    rw [Nat.mul_comm] at this; omega
  · apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm] at hl; exact hl

theorem cfgE_cover (U : Nat) (hU : 0 < U) : cfgE.Cover U := by
  intro l hl hnA
  dsimp only [cfgE] at hl
  obtain ⟨c, r, hlr, hr, hc⟩ := decomp_c U l 3 hU hl
  have pi := pair_i r
  have mle := minus_le_plus r
  have ple := plus_le r
  have bp := isB_plus r
  have bm := isB_minus r
  have hmp : minus r ≤ plus r := mle
  have hc3 : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc3 with rfl | rfl | rfl
  · by_cases h0 : r = 0
    · subst h0; exfalso; apply hnA
      have := Cfg.InA.mk cfgE (U := U) (c := 0) (ρ := 0) IsB.zero hU (by alE)
      simpa [hlr] using this
    · have hp : plus r ≠ 0 := by omega
      refine ⟨2 * U + plus r, 1 * U + minus r, 1, Cfg.InA.mk cfgE bp (by omega) (by alE),
        Cfg.InA.mk cfgE bm (by omega) (by alE), ?_, ?_, ?_, ?_⟩ <;> finE
  · by_cases hb : IsB r
    · exfalso; apply hnA
      have := Cfg.InA.mk cfgE (U := U) (c := 1) (ρ := r) hb hr (by alE)
      rw [hlr]; exact this
    · have hne : plus r ≠ minus r := fun h => hb ((plus_eq_minus_iff r).1 h)
      refine ⟨1 * U + plus r, 1 * U + minus r, 0, Cfg.InA.mk cfgE bp (by omega) (by alE),
        Cfg.InA.mk cfgE bm (by omega) (by alE), ?_, ?_, ?_, ?_⟩ <;> finE
  · by_cases h0 : r = 0
    · subst h0
      refine ⟨1 * U + 0, 0, 0, Cfg.InA.mk cfgE IsB.zero hU (by alE),
        Cfg.InA.zero cfgE_good hU, ?_, ?_, ?_, ?_⟩ <;> finE
    · by_cases hb : IsB r
      · exfalso; apply hnA
        have := Cfg.InA.mk cfgE (U := U) (c := 2) (ρ := r) hb hr (by alE)
        rw [hlr]; exact this
      · have hne : plus r ≠ minus r := fun h => hb ((plus_eq_minus_iff r).1 h)
        by_cases hm : minus r = 0
        · refine ⟨1 * U + plus r, 0, 0, Cfg.InA.mk cfgE bp (by omega) (by alE),
            Cfg.InA.zero cfgE_good hU, ?_, ?_, ?_, ?_⟩ <;> finE
        · refine ⟨2 * U + plus r, 2 * U + minus r, 0, Cfg.InA.mk cfgE bp (by omega) (by alE),
            Cfg.InA.mk cfgE bm (by omega) (by alE), ?_, ?_, ?_, ?_⟩ <;> finE

theorem cfgO_cover (U : Nat) (hU : 0 < U) : cfgO.Cover U := by
  intro l hl hnA
  dsimp only [cfgO] at hl
  obtain ⟨c, r, hlr, hr, hc⟩ := decomp_c U l 9 hU hl
  have pi := pair_i r
  have mle := minus_le_plus r
  have ple := plus_le r
  have bp := isB_plus r
  have bm := isB_minus r
  have hc9 : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 := by omega
  rcases hc9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · by_cases h0 : r = 0
    · subst h0; exfalso; apply hnA
      have := Cfg.InA.mk cfgO (U := U) (c := 0) (ρ := 0) IsB.zero hU (by alO)
      simpa [hlr] using this
    · have hp : plus r ≠ 0 := by omega
      refine ⟨6 * U + plus r, 3 * U + minus r, 1, Cfg.InA.mk cfgO bp (by omega) (by alO),
        Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · by_cases h0 : r = 0
    · subst h0
      refine ⟨5 * U + 0, 0, 1, Cfg.InA.mk cfgO IsB.zero hU (by alO),
        Cfg.InA.zero cfgO_good hU, ?_, ?_, ?_, ?_⟩ <;> finO
    · have hp : plus r ≠ 0 := by omega
      refine ⟨6 * U + plus r, 2 * U + minus r, 1, Cfg.InA.mk cfgO bp (by omega) (by alO),
        Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · by_cases hb : IsB r
    · exfalso; apply hnA
      have := Cfg.InA.mk cfgO (U := U) (c := 2) (ρ := r) hb hr (by alO)
      rw [hlr]; exact this
    · have hne : plus r ≠ minus r := fun h => hb ((plus_eq_minus_iff r).1 h)
      refine ⟨2 * U + plus r, 2 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
        Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · by_cases hb : IsB r
    · exfalso; apply hnA
      have := Cfg.InA.mk cfgO (U := U) (c := 3) (ρ := r) hb hr (by alO)
      rw [hlr]; exact this
    · have hne : plus r ≠ minus r := fun h => hb ((plus_eq_minus_iff r).1 h)
      refine ⟨3 * U + plus r, 3 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
        Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · refine ⟨3 * U + plus r, 2 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
      Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · by_cases hb : IsB r
    · exfalso; apply hnA
      have := Cfg.InA.mk cfgO (U := U) (c := 5) (ρ := r) hb hr (by alO)
      rw [hlr]; exact this
    · have hne : plus r ≠ minus r := fun h => hb ((plus_eq_minus_iff r).1 h)
      refine ⟨5 * U + plus r, 5 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
        Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · by_cases h0 : r = 0
    · subst h0
      refine ⟨3 * U + 0, 0, 0, Cfg.InA.mk cfgO IsB.zero hU (by alO),
        Cfg.InA.zero cfgO_good hU, ?_, ?_, ?_, ?_⟩ <;> finO
    · by_cases hb : IsB r
      · exfalso; apply hnA
        have := Cfg.InA.mk cfgO (U := U) (c := 6) (ρ := r) hb hr (by alO)
        rw [hlr]; exact this
      · have hne : plus r ≠ minus r := fun h => hb ((plus_eq_minus_iff r).1 h)
        by_cases hm : minus r = 0
        · refine ⟨3 * U + plus r, 0, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
            Cfg.InA.zero cfgO_good hU, ?_, ?_, ?_, ?_⟩ <;> finO
        · refine ⟨6 * U + plus r, 6 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
            Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · refine ⟨5 * U + plus r, 3 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
      Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO
  · refine ⟨5 * U + plus r, 2 * U + minus r, 0, Cfg.InA.mk cfgO bp (by omega) (by alO),
      Cfg.InA.mk cfgO bm (by omega) (by alO), ?_, ?_, ?_, ?_⟩ <;> finO

/-! Part 8: the enumeration `Fa` of `1 + A + N·B` is greedy (abstract version) -/

def alphaJ (J d j : Nat) : Nat :=
  if j = 0 then 0 else if j ≤ J then d + tern (j - 1) else d + tern j

def Fa (P p J d n : Nat) : Nat := 1 + alphaJ J d ((n - 1) % P) + 3 ^ p * tern ((n - 1) / P)

theorem alphaJ_mono {J d : Nat} (hd : 1 ≤ d) {j j' : Nat} (h : j < j') :
    alphaJ J d j < alphaJ J d j' := by
  unfold alphaJ
  by_cases a : j = 0
  · subst a
    have : j' ≠ 0 := by omega
    simp only [this, if_true, if_false, Nat.lt_irrefl]
    split <;> omega
  · have : j' ≠ 0 := by omega
    simp only [a, this, if_false]
    by_cases b : j ≤ J <;> by_cases c : j' ≤ J <;> simp only [b, c, if_true, if_false]
    · have := tern_lt_of_lt (j-1) (j'-1) (by omega); omega
    · have := tern_lt_of_lt (j-1) j' (by omega); omega
    · omega
    · have := tern_lt_of_lt j j' h; omega

theorem divmod' {P q j : Nat} (hP : 0 < P) (hj : j < P) :
    (j + P * q) % P = j ∧ (j + P * q) / P = q := divmod_unique hP hj

structure Shape (C : Cfg) (U P J d : Nat) : Prop where
  fwd : ∀ i, i < P → i ≠ J → C.InA U (d + tern i)
  bwd : ∀ a, C.InA U a → a = 0 ∨ ∃ i, i < P ∧ i ≠ J ∧ a = d + tern i

theorem Shape.alpha_mem {C : Cfg} {U P J d : Nat} (G : C.Good) (hU : 0 < U) (S : Shape C U P J d)
    (hJP : J < P) {j : Nat} (hj : j < P) : C.InA U (alphaJ J d j) := by
  unfold alphaJ
  by_cases a : j = 0
  · simp only [a, if_true]; exact Cfg.InA.zero G hU
  · simp only [a, if_false]
    by_cases b : j ≤ J
    · simp only [b, if_true]; exact S.fwd (j-1) (by omega) (by omega)
    · simp only [b, if_false]; exact S.fwd j hj (by omega)

theorem Shape.alpha_surj {C : Cfg} {U P J d : Nat} (G : C.Good) (hU : 0 < U) (S : Shape C U P J d)
    (hJP : J < P) {a : Nat} (h : C.InA U a) : ∃ j, j < P ∧ alphaJ J d j = a := by
  rcases S.bwd a h with h0 | ⟨i, hi, hiJ, e⟩
  · exact ⟨0, by omega, by simp [alphaJ, h0]⟩
  · by_cases c : i < J
    · refine ⟨i + 1, by omega, ?_⟩
      unfold alphaJ
      have : i + 1 ≠ 0 := by omega
      have : i + 1 ≤ J := by omega
      simp [*]
    · refine ⟨i, hi, ?_⟩
      unfold alphaJ
      have : i ≠ 0 := by omega
      have : ¬ i ≤ J := by omega
      simp [*]

theorem Fa_greedy {C : Cfg} (G : C.Good) (cov : ∀ U, 0 < U → C.Cover U)
    {k p U P J d : Nat} (hk : U = 3^k) (hP : P = 2^p) (hN : 3^p = C.M * U) (hd : d = C.dm * U)
    (hJ1 : 1 ≤ J) (hJP : J < P) (S : Shape C U P J d) : Greedy d (Fa P p J d) := by
  have hU : 0 < U := by rw [hk]; exact pow_pos' k (by decide)
  have hP0 : 0 < P := by omega
  have hd1 : 1 ≤ d := by
    have := G.dm_pos; rw [hd]; exact Nat.mul_pos (by omega) hU
  have hNpos : 0 < 3^p := pow_pos' p (by decide)
  have hAlt : ∀ j, j < P → alphaJ J d j < 3^p := by
    intro j hj; rw [hN]; exact (S.alpha_mem G hU hJP hj).lt G hU
  have Fa_blk : ∀ q j, j < P → Fa P p J d (j + P * q + 1) = 1 + alphaJ J d j + 3^p * tern q := by
    intro q j hj
    unfold Fa
    have e : j + P * q + 1 - 1 = j + P * q := by omega
    rw [e, (divmod' hP0 hj).1, (divmod' hP0 hj).2]
  have decomp : ∀ n, 1 ≤ n → ∃ q j, j < P ∧ n = j + P * q + 1 := by
    intro n hn
    refine ⟨(n-1) / P, (n-1) % P, Nat.mod_lt _ hP0, ?_⟩
    have := Nat.mod_add_div (n-1) P
    omega
  have hinc : ∀ n, 1 ≤ n → Fa P p J d n < Fa P p J d (n+1) := by
    intro n hn
    obtain ⟨q, j, hj, rfl⟩ := decomp n hn
    rw [Fa_blk q j hj]
    by_cases h : j + 1 < P
    · have e : j + P * q + 1 + 1 = (j + 1) + P * q + 1 := by omega
      rw [e, Fa_blk q (j+1) h]
      have := alphaJ_mono (J := J) hd1 (show j < j + 1 by omega)
      omega
    · have hj1 : j + 1 = P := by omega
      have e : j + P * q + 1 + 1 = 0 + P * (q + 1) + 1 := by
        rw [Nat.mul_add]; omega
      rw [e, Fa_blk (q+1) 0 hP0]
      have h1 := alphaJ_mono (J := J) hd1 (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (by omega : 1 ≤ 1))
      have h2 := hAlt j hj
      have h3 : tern q + 1 ≤ tern (q+1) := tern_lt_of_lt q (q+1) (Nat.lt_succ_self q)
      have h4 : 3^p * (tern q + 1) ≤ 3^p * tern (q+1) := Nat.mul_le_mul_left _ h3
      rw [Nat.mul_add] at h4
      have h5 : alphaJ J d 0 = 0 := by simp [alphaJ]
      omega
  have hX : ∀ n, 1 ≤ n → 1 ≤ Fa P p J d n ∧ C.InX U (Fa P p J d n - 1) := by
    intro n hn
    obtain ⟨q, j, hj, rfl⟩ := decomp n hn
    rw [Fa_blk q j hj]
    refine ⟨by omega, alphaJ J d j, tern q, S.alpha_mem G hU hJP hj, isB_tern q, ?_⟩
    rw [← hN]; omega
  have hF1 : Fa P p J d 1 = 1 := by simp [Fa, alphaJ, tern_zero]
  have hF2 : Fa P p J d 2 = 1 + d := by
    have := Fa_blk 0 1 (by omega)
    have e : (1 + P * 0 + 1) = 2 := by omega
    rw [e] at this; rw [this]
    have h5 : alphaJ J d 1 = d := by
      unfold alphaJ
      have : (1:Nat) ≠ 0 := by omega
      simp [this, hJ1, tern_zero]
    rw [h5]; simp [tern_zero]
  have hImg : ∀ x, C.InX U x → ∃ n, 1 ≤ n ∧ Fa P p J d n = 1 + x := by
    rintro x ⟨α, β, hα, hβ, rfl⟩
    obtain ⟨q, rfl⟩ := hβ.surj
    obtain ⟨j, hj, e⟩ := S.alpha_surj G hU hJP hα
    refine ⟨j + P * q + 1, by omega, ?_⟩
    rw [Fa_blk q j hj, e, ← hN]; omega
  refine greedy_of_X (C.InX U) d hd1 (Fa P p J d) hinc hX hF1 hF2 hImg ?_ ?_
  · intro x y z hx hy hz e; exact Cfg.free G k hk hx hy hz e
  · intro x hx hnx
    rw [hd] at hx
    exact Cfg.Xcover G hU (cov U hU) hx hnx

/-! Part 9: shape lemmas (the explicit description of `A`) -/

theorem tern_one : tern 1 = 1 := by rw [tern_eq]; simp [tern_zero]
theorem tern_two : tern 2 = 3 := by rw [tern_eq]; simp [tern_one]
theorem tern_three : tern 3 = 4 := by rw [tern_eq]; simp [tern_one]

theorem tern_split (k i : Nat) : tern i = 3^k * tern (i / 2^k) + tern (i % 2^k) := by
  have h2 : 0 < 2^k := pow_pos' k (by decide)
  have := tern_concat k (i / 2^k) (i % 2^k) (Nat.mod_lt _ h2)
  have e : i / 2^k * 2^k + i % 2^k = i := by
    have := Nat.mod_add_div i (2^k); rw [Nat.mul_comm] at this; omega
  rw [e] at this; exact this

theorem tern_pos {j : Nat} (h : j ≠ 0) : 0 < tern j := by
  have := tern_lt_of_lt 0 j (by omega); rw [tern_zero] at this; exact this

theorem shapeE (k : Nat) : Shape cfgE (3^k) (2^(k+1)) (2^k) (3^k) where
  fwd := by
    intro i hi hiJ
    have h2 : 0 < 2^k := pow_pos' k (by decide)
    have hsplit := tern_split k i
    have hmd := Nat.mod_add_div i (2^k)
    have hP : 2^(k+1) = 2^k * 2 := Nat.pow_succ ..
    have hq : i / 2^k < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hb := isB_tern (i % 2^k)
    have hl : tern (i % 2^k) < 3^k := by
      have := tern_le k (i % 2^k) (Nat.mod_lt _ h2); omega
    have hq' : i / 2^k = 0 ∨ i / 2^k = 1 := by generalize i / 2^k = q at hq ⊢; omega
    rcases hq' with hq0 | hq1
    · have e : 3^k + tern i = 1 * 3^k + tern (i % 2^k) := by
        rw [hsplit, hq0, tern_zero]; omega
      rw [e]; exact Cfg.InA.mk cfgE hb hl (by alE)
    · have e : 3^k + tern i = 2 * 3^k + tern (i % 2^k) := by
        rw [hsplit, hq1, tern_one]; omega
      have hj : i % 2^k ≠ 0 := by
        intro h; apply hiJ; rw [hq1] at hmd; omega
      have hp := tern_pos hj
      rw [e]; exact Cfg.InA.mk cfgE hb hl (by alE)
  bwd := by
    rintro a ⟨c, ρ, hρ, hlt, ha, hal⟩
    dsimp only [cfgE] at hal
    have h2 : 0 < 2^k := pow_pos' k (by decide)
    have hP : 2^(k+1) = 2^k * 2 := Nat.pow_succ ..
    have hc : (ρ = 0 ∧ c = 0) ∨ c = 1 ∨ (ρ ≠ 0 ∧ c = 2) := by omega
    rcases hc with ⟨h0, rfl⟩ | rfl | ⟨h0, rfl⟩
    · left; subst h0; omega
    · right
      obtain ⟨j, hj, e⟩ := isB_surj_lt hρ hlt
      exact ⟨j, by omega, by omega, by omega⟩
    · right
      obtain ⟨j, hj, e⟩ := isB_surj_lt hρ hlt
      have hj0 : j ≠ 0 := by intro h; subst h; rw [tern_zero] at e; omega
      have t := tern_concat k 1 j hj
      rw [tern_one] at t
      refine ⟨1 * 2^k + j, by omega, by omega, ?_⟩
      omega

theorem shapeO (k : Nat) : Shape cfgO (3^k) (2^(k+2)) (3 * 2^k) (2 * 3^k) where
  fwd := by
    intro i hi hiJ
    have h2 : 0 < 2^k := pow_pos' k (by decide)
    have hsplit := tern_split k i
    have hmd := Nat.mod_add_div i (2^k)
    have hP : 2^(k+2) = 2^k * 4 := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hq : i / 2^k < 4 := Nat.div_lt_of_lt_mul (by omega)
    have hb := isB_tern (i % 2^k)
    have hl : tern (i % 2^k) < 3^k := by
      have := tern_le k (i % 2^k) (Nat.mod_lt _ h2); omega
    have hq' : i / 2^k = 0 ∨ i / 2^k = 1 ∨ i / 2^k = 2 ∨ i / 2^k = 3 := by generalize i / 2^k = q at hq ⊢; omega
    rcases hq' with hq0 | hq1 | hq2 | hq3
    · have e : 2 * 3^k + tern i = 2 * 3^k + tern (i % 2^k) := by
        rw [hsplit, hq0, tern_zero]; omega
      rw [e]; exact Cfg.InA.mk cfgO hb hl (by alO)
    · have e : 2 * 3^k + tern i = 3 * 3^k + tern (i % 2^k) := by
        rw [hsplit, hq1, tern_one]; omega
      rw [e]; exact Cfg.InA.mk cfgO hb hl (by alO)
    · have e : 2 * 3^k + tern i = 5 * 3^k + tern (i % 2^k) := by
        rw [hsplit, hq2, tern_two]; omega
      rw [e]; exact Cfg.InA.mk cfgO hb hl (by alO)
    · have e : 2 * 3^k + tern i = 6 * 3^k + tern (i % 2^k) := by
        rw [hsplit, hq3, tern_three]; omega
      have hj : i % 2^k ≠ 0 := by
        intro h; apply hiJ; rw [hq3] at hmd; omega
      have hp := tern_pos hj
      rw [e]; exact Cfg.InA.mk cfgO hb hl (by alO)
  bwd := by
    rintro a ⟨c, ρ, hρ, hlt, ha, hal⟩
    dsimp only [cfgO] at hal
    have h2 : 0 < 2^k := pow_pos' k (by decide)
    have hP : 2^(k+2) = 2^k * 4 := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hc : (ρ = 0 ∧ c = 0) ∨ c = 2 ∨ c = 3 ∨ c = 5 ∨ (ρ ≠ 0 ∧ c = 6) := by omega
    rcases hc with ⟨h0, rfl⟩ | rfl | rfl | rfl | ⟨h0, rfl⟩
    · left; subst h0; omega
    · right
      obtain ⟨j, hj, e⟩ := isB_surj_lt hρ hlt
      exact ⟨j, by omega, by omega, by omega⟩
    · right
      obtain ⟨j, hj, e⟩ := isB_surj_lt hρ hlt
      have t := tern_concat k 1 j hj
      rw [tern_one] at t
      refine ⟨1 * 2^k + j, by omega, by omega, ?_⟩
      omega
    · right
      obtain ⟨j, hj, e⟩ := isB_surj_lt hρ hlt
      have t := tern_concat k 2 j hj
      rw [tern_two] at t
      refine ⟨2 * 2^k + j, by omega, by omega, ?_⟩
      omega
    · right
      obtain ⟨j, hj, e⟩ := isB_surj_lt hρ hlt
      have hj0 : j ≠ 0 := by intro h; subst h; rw [tern_zero] at e; omega
      have t := tern_concat k 3 j hj
      rw [tern_three] at t
      refine ⟨3 * 2^k + j, by omega, by omega, ?_⟩
      omega

/-! Part 10: the closed form of the paper, and the main theorem -/

/-- `P = 2^⌊(m+3)/2⌋` -/
def Pm (m : Nat) : Nat := 2 ^ ((m + 3) / 2)
/-- `d = (1 + [m odd]) 3^⌊m/2⌋` -/
def dm' (m : Nat) : Nat := (1 + m % 2) * 3 ^ (m / 2)
/-- `J = 3P/4` (m odd), `P/2` (m even) -/
def Jm (m : Nat) : Nat := if m % 2 = 1 then 3 * Pm m / 4 else Pm m / 2

/-- the closed form `F(m,n) = b(n-1) + z + (1-z)(d - (t-1)/2 + u (t+1)/2)` (values in `ℤ`) -/
def Fp (m n : Nat) : Int :=
  let j := (n - 1) % Pm m
  let t : Int := ((3 ^ nu2 j : Nat) : Int)
  let z : Int := if j = 0 then 1 else 0
  let u : Int := if Jm m < j then 1 else 0
  (bsum (n - 1) : Int) + z + (1 - z) * ((dm' m : Int) - (t - 1) / 2 + u * ((t + 1) / 2))

theorem three_pow_odd (v : Nat) : 3 ^ v % 2 = 1 := by
  induction v with
  | zero => simp
  | succ v ih => rw [Nat.pow_succ]; omega

theorem Fp_eq_Fa (m n : Nat) (hn : 1 ≤ n) :
    Fp m n = (Fa (Pm m) ((m + 3) / 2) (Jm m) (dm' m) n : Int) := by
  have hP0 : 0 < Pm m := pow_pos' _ (by decide)
  obtain ⟨q, j, hj, rfl⟩ : ∃ q j, j < Pm m ∧ n = j + Pm m * q + 1 := by
    refine ⟨(n-1) / Pm m, (n-1) % Pm m, Nat.mod_lt _ hP0, ?_⟩
    have := Nat.mod_add_div (n-1) (Pm m); omega
  have e : j + Pm m * q + 1 - 1 = j + Pm m * q := by omega
  have hb : bsum (j + Pm m * q) = 3 ^ ((m+3)/2) * tern q + tern j := by
    rw [bsum_eq_tern]
    have := tern_concat ((m+3)/2) q j hj
    have e2 : j + Pm m * q = q * 2 ^ ((m+3)/2) + j := by
      unfold Pm; rw [Nat.mul_comm (2 ^ ((m+3)/2)) q]; omega
    rw [e2]; exact this
  unfold Fp Fa
  simp only [e, (divmod' hP0 hj).1, (divmod' hP0 hj).2, hb]
  unfold alphaJ
  by_cases h0 : j = 0
  · subst h0; simp [tern_zero] <;> omega
  · have hstep := tern_step j (by omega)
    have hodd := three_pow_odd (nu2 j)
    simp only [h0, if_false]
    generalize 3 ^ nu2 j = T at hstep hodd ⊢
    by_cases hJ : j ≤ Jm m
    · have : ¬ Jm m < j := by omega
      simp only [hJ, this, if_true, if_false]
      omega
    · have : Jm m < j := by omega
      simp only [hJ, this, if_true, if_false]
      omega

theorem Fa_greedy_m (m : Nat) : Greedy (dm' m) (Fa (Pm m) ((m + 3) / 2) (Jm m) (dm' m)) := by
  have h2 : 0 < 2 ^ (m / 2) := pow_pos' _ (by decide)
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · -- m = 2k
    obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have ep : (2 * k + 3) / 2 = k + 1 := by omega
    have eP : Pm (2 * k) = 2 ^ (k + 1) := by unfold Pm; rw [ep]
    have eJ : Jm (2 * k) = 2 ^ k := by
      unfold Jm; rw [eP]; have : (2 * k) % 2 = 0 := by omega
      simp [this, Nat.pow_succ] <;> omega
    have ed : dm' (2 * k) = 3 ^ k := by
      unfold dm'; have : (2 * k) % 2 = 0 := by omega
      have h' : 2 * k / 2 = k := by omega
      rw [this, h'] <;> omega
    rw [eP, eJ, ed, ep]
    have hk : 0 < 2 ^ k := pow_pos' _ (by decide)
    exact Fa_greedy (C := cfgE) cfgE_good (fun U hU => cfgE_cover U hU) (k := k) (U := 3 ^ k)
      (p := k + 1) rfl rfl (by dsimp only [cfgE]; rw [Nat.pow_succ]; omega)
      (by dsimp only [cfgE] <;> omega) (by omega) (by rw [Nat.pow_succ] <;> omega) (shapeE k)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have ep : (2 * k + 1 + 3) / 2 = k + 2 := by omega
    have eP : Pm (2 * k + 1) = 2 ^ (k + 2) := by unfold Pm; rw [ep]
    have eJ : Jm (2 * k + 1) = 3 * 2 ^ k := by
      unfold Jm; rw [eP]
      have : (2 * k + 1) % 2 = 1 := by omega
      simp only [this, if_true]
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have ed : dm' (2 * k + 1) = 2 * 3 ^ k := by
      unfold dm'
      have : (2 * k + 1) % 2 = 1 := by omega
      have h' : (2 * k + 1) / 2 = k := by omega
      rw [this, h']
    rw [eP, eJ, ed, ep]
    have hk : 0 < 2 ^ k := pow_pos' _ (by decide)
    exact Fa_greedy (C := cfgO) cfgO_good (fun U hU => cfgO_cover U hU) (k := k) (U := 3 ^ k)
      (p := k + 2) rfl rfl (by dsimp only [cfgO]; rw [Nat.pow_succ, Nat.pow_succ]; omega)
      (by dsimp only [cfgO] <;> omega) (by omega) (by rw [Nat.pow_succ, Nat.pow_succ] <;> omega) (shapeO k)

/-- **Main theorem.** The greedy sequence `T(m,·)` (Definition `Greedy`) is given by the closed form. -/
theorem A093682_closed_form (m : Nat) (T : Nat → Nat) (hT : Greedy (dm' m) T) :
    ∀ n, 1 ≤ n → (T n : Int) = Fp m n := by
  intro n hn
  rw [Fp_eq_Fa m n hn]
  have := greedy_unique hT (Fa_greedy_m m) n hn
  rw [this]

/-- The greedy sequence exists (so the statement is not vacuous): it is `Fa`. -/
theorem A093682_exists (m : Nat) : ∃ T : Nat → Nat, Greedy (dm' m) T := ⟨_, Fa_greedy_m m⟩

/-! sanity checks of the definitions (computed, not part of the proof) -/
#eval (List.range 10).map fun i => Fp 0 (i+1)   -- Szekeres A003278: 1,2,4,5,10,11,13,14,28,29
#eval (List.range 10).map fun i => Fp 1 (i+1)
#eval (List.range 10).map fun i => Fp 2 (i+1)
#eval (List.range 10).map fun i => Fp 3 (i+1)
#print axioms A093682_closed_form
