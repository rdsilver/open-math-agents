import OMAReductions.R_FusibleNumber_conj_7_1_R1

/-!
# Step H1 of the reduction `FusibleNumber.conj_7_1.R1`: the reflection of the successor

For consecutive fusible numbers `x < y` the number `2 * x + 1 - y` is fusible. It is the first part of
`FusibleAux.H1_statement`, which describes all the successors of `x`: `2 * x + 1 - y`, `2 * y - x` and
every `x + (2 - 1 / 2 ^ k) * (y - x)` are fusible, and the latter are the only fusible numbers strictly
between `x` and `2 * y - x`. The hypothesis `0 < x` of the step is not needed.

The proof formalises Section 2 of Erickson, Nivasch, Xu, *Fusible numbers and Peano Arithmetic*
(arXiv 2003.14342) with a height-indexed predicate `Fus h z` (`z` has a representation tree of height
exactly `h`): Lemma 2.8 (`Fus.fwd`), Lemma 2.9 (`Fus.back`), Lemma 2.12 (`no_fus_gap`, `max_succ`),
Corollary 2.13 (`chain`, `classify`), together with the reflection `Fus.shift` (`z + 1 - 2⁻⁽ʰ⁺¹⁾` is
fusible) and `Fus.top` (`z + 2⁻ʰ` is fusible).
-/

namespace FusibleAux

open FusibleNumber

/-- `Fus h z`: the number `z` has a representation tree of height exactly `h`
(the taller subtree is listed first). -/
inductive Fus : ℕ → ℚ → Prop
  | zero : Fus 0 0
  | fuse {h k : ℕ} {a b : ℚ} : Fus h a → Fus k b → k ≤ h → |a - b| < 1 →
      Fus (h + 1) ((a + b + 1) / 2)

theorem Fus.isFusible {h : ℕ} {z : ℚ} (hz : Fus h z) : IsFusible z := by
  induction hz with
  | zero => exact IsFusible.zero
  | fuse _ _ _ hab iha ihb => exact IsFusible.fuse _ _ iha ihb hab

/-- Fusing two representations of arbitrary heights: the height is `max + 1`. -/
theorem Fus.fuse_max {h k : ℕ} {a b : ℚ} (ha : Fus h a) (hb : Fus k b) (hab : |a - b| < 1) :
    Fus (max h k + 1) ((a + b + 1) / 2) := by
  rcases le_total k h with hkh | hhk
  · rw [max_eq_left hkh]
    exact Fus.fuse ha hb hkh hab
  · rw [max_eq_right hhk]
    have e : (a + b + 1) / 2 = (b + a + 1) / 2 := by ring
    rw [e]
    exact Fus.fuse hb ha hhk (by rw [abs_sub_comm]; exact hab)

theorem exists_fus {z : ℚ} (hz : IsFusible z) : ∃ h, Fus h z := by
  induction hz with
  | zero => exact ⟨0, Fus.zero⟩
  | fuse a b _ _ hab iha ihb =>
    obtain ⟨h, ha⟩ := iha
    obtain ⟨k, hb⟩ := ihb
    exact ⟨max h k + 1, Fus.fuse_max ha hb hab⟩

/-- A number with a representation of height `h` is an integer multiple of `2⁻ʰ`. -/
theorem Fus.grid {h : ℕ} {z : ℚ} (hz : Fus h z) : ∃ N : ℤ, z = N / 2 ^ h := by
  induction hz with
  | zero => exact ⟨0, by simp⟩
  | @fuse h k a b _ _ hk _ iha ihb =>
    obtain ⟨A, rfl⟩ := iha
    obtain ⟨B, rfl⟩ := ihb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨A + B * 2 ^ d + 2 ^ (k + d), ?_⟩
    push_cast
    rw [pow_succ, pow_add]
    field_simp

theorem Fus.grid_le {h k : ℕ} {z : ℚ} (hz : Fus h z) (hk : h ≤ k) : ∃ N : ℤ, z = N / 2 ^ k := by
  obtain ⟨N, rfl⟩ := hz.grid
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨N * 2 ^ d, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

/-- Two points of the grid `2⁻ᴷ ℤ` that differ are at least `2⁻ᴷ` apart. -/
theorem grid_step {K : ℕ} {a b : ℚ} (ha : ∃ N : ℤ, a = N / 2 ^ K) (hb : ∃ N : ℤ, b = N / 2 ^ K)
    (hab : a < b) : a + 1 / 2 ^ K ≤ b := by
  obtain ⟨N, rfl⟩ := ha
  obtain ⟨M, rfl⟩ := hb
  have hpos : (0 : ℚ) < 2 ^ K := by positivity
  have hNM : (N : ℚ) < M := by
    rwa [div_lt_div_iff_of_pos_right hpos] at hab
  have hNM' : N + 1 ≤ M := by exact_mod_cast hNM
  have h2 : (N : ℚ) + 1 ≤ M := by exact_mod_cast hNM'
  rw [← add_div]
  exact div_le_div_of_nonneg_right h2 hpos.le

/-- Key consequence of the grid lemmas: if `a` has a representation of height `h`, `b` one of
height `k ≤ h`, and `|a - b| < 1`, then in fact `|a - b| ≤ 1 - 2⁻ʰ`. -/
theorem Fus.diff_bounds {h k : ℕ} {a b : ℚ} (ha : Fus h a) (hb : Fus k b) (hk : k ≤ h)
    (hab : |a - b| < 1) : -1 + 1 / 2 ^ h ≤ a - b ∧ a - b ≤ 1 - 1 / 2 ^ h := by
  obtain ⟨A, hA⟩ := ha.grid
  obtain ⟨B, hB⟩ := hb.grid_le hk
  rw [abs_lt] at hab
  have hpos : (0 : ℚ) < 2 ^ h := by positivity
  have g1 : ∃ N : ℤ, b + 1 = N / 2 ^ h := ⟨B + 2 ^ h, by rw [hB]; push_cast; field_simp⟩
  have g2 : ∃ N : ℤ, b - 1 = N / 2 ^ h := ⟨B - 2 ^ h, by rw [hB]; push_cast; field_simp⟩
  have s1 := grid_step ⟨A, hA⟩ g1 (by linarith)
  have s2 := grid_step g2 ⟨A, hA⟩ (by linarith)
  constructor <;> linarith

theorem isFusible_add_half {z : ℚ} (hz : IsFusible z) : IsFusible (z + 1 / 2) := by
  have h1 := IsFusible.fuse z z hz hz (by simp)
  have e : (z + z + 1) / 2 = z + 1 / 2 := by ring
  rwa [e] at h1

theorem isFusible_add_one {z : ℚ} (hz : IsFusible z) : IsFusible (z + 1) := by
  have h1 := isFusible_add_half (isFusible_add_half hz)
  have e : z + 1 / 2 + 1 / 2 = z + 1 := by ring
  rwa [e] at h1

theorem Fus.add_half {h : ℕ} {z : ℚ} (hz : Fus h z) : Fus (h + 1) (z + 1 / 2) := by
  have h1 := Fus.fuse hz hz le_rfl (by simp)
  have e : (z + z + 1) / 2 = z + 1 / 2 := by ring
  rwa [e] at h1

theorem Fus.add_one {h : ℕ} {z : ℚ} (hz : Fus h z) : Fus (h + 2) (z + 1) := by
  have h1 := hz.add_half.add_half
  have e : z + 1 / 2 + 1 / 2 = z + 1 := by ring
  rwa [e] at h1

/-- Paper Lemma 2.8. -/
theorem Fus.fwd {h : ℕ} {z : ℚ} (hz : Fus h z) : Fus (h + 1) (z + 1 / 2 ^ (h + 1)) := by
  induction hz with
  | zero =>
    have h1 := Fus.fuse Fus.zero Fus.zero le_rfl (by simp)
    have e : ((0 : ℚ) + 0 + 1) / 2 = 0 + 1 / 2 ^ (0 + 1) := by norm_num
    rwa [e] at h1
  | @fuse h k a b ha hb hk hab iha ihb =>
    obtain ⟨_, hub⟩ := Fus.diff_bounds ha hb hk hab
    have hpos : (0 : ℚ) < 1 / 2 ^ h := by positivity
    have hhalf : (1 : ℚ) / 2 ^ (h + 1) = (1 / 2 ^ h) / 2 := by
      rw [pow_succ]; field_simp
    have e : (a + b + 1) / 2 + 1 / 2 ^ (h + 1 + 1) = (a + 1 / 2 ^ (h + 1) + b + 1) / 2 := by
      rw [pow_succ _ (h + 1)]; field_simp; ring
    rw [e]
    refine Fus.fuse iha hb (by omega) ?_
    rw [abs_lt] at hab ⊢
    constructor <;> linarith

/-- A height-`0` representation is the number `0`. -/
theorem Fus.eq_zero {z : ℚ} (hz : Fus 0 z) : z = 0 := by
  cases hz
  rfl

theorem Fus.back_aux {n : ℕ} {z : ℚ} (hz : Fus n z) : ∀ h, n = h + 1 →
    (∃ k, h ≤ k ∧ Fus k (z - 1 / 2 ^ (h + 1))) ∧
      (∃ k, k ≤ h + 1 ∧ Fus k (z - 1 / 2 ^ (h + 1))) := by
  induction hz with
  | zero => intro h hh; omega
  | @fuse h k a b ha hb hk hab iha ihb =>
    intro h₀ hh
    obtain rfl : h = h₀ := by omega
    clear hh
    cases h with
    | zero =>
      have ha0 := ha.eq_zero
      have hk0 : k = 0 := by omega
      subst hk0
      have hb0 := hb.eq_zero
      subst ha0 hb0
      have e : ((0 : ℚ) + 0 + 1) / 2 - 1 / 2 ^ (0 + 1) = 0 := by norm_num
      rw [e]
      exact ⟨⟨0, le_rfl, Fus.zero⟩, ⟨0, by omega, Fus.zero⟩⟩
    | succ h' =>
      obtain ⟨⟨k₁, hk₁, t₁⟩, ⟨k₂, hk₂, t₂⟩⟩ := iha h' rfl
      obtain ⟨hlb, _⟩ := Fus.diff_bounds ha hb hk hab
      have hpos : (0 : ℚ) < 1 / 2 ^ (h' + 1) := by positivity
      have e : (a + b + 1) / 2 - 1 / 2 ^ (h' + 1 + 1) = (a - 1 / 2 ^ (h' + 1) + b + 1) / 2 := by
        rw [pow_succ _ (h' + 1)]; field_simp; ring
      rw [e]
      rw [abs_lt] at hab
      rcases eq_or_lt_of_le (show (-1 : ℚ) ≤ a - 1 / 2 ^ (h' + 1) - b by linarith) with heq | hlt
      · have e2 : (a - 1 / 2 ^ (h' + 1) + b + 1) / 2 = b := by linarith
        have e3 : b = a - 1 / 2 ^ (h' + 1) + 1 := by linarith
        rw [e2]
        refine ⟨⟨k₁ + 2, by omega, ?_⟩, ⟨k, by omega, hb⟩⟩
        rw [e3]
        exact t₁.add_one
      · have hab' : |a - 1 / 2 ^ (h' + 1) - b| < 1 := by
          rw [abs_lt]
          constructor <;> linarith
        exact ⟨⟨max k₁ k + 1, by omega, Fus.fuse_max t₁ hb hab'⟩,
          ⟨max k₂ k + 1, by omega, Fus.fuse_max t₂ hb hab'⟩⟩

/-- Paper Lemma 2.9: both a tall and a short representation of `z - 2⁻⁽ʰ⁺¹⁾`. -/
theorem Fus.back {h : ℕ} {z : ℚ} (hz : Fus (h + 1) z) :
    (∃ k, h ≤ k ∧ Fus k (z - 1 / 2 ^ (h + 1))) ∧ (∃ k, k ≤ h + 1 ∧ Fus k (z - 1 / 2 ^ (h + 1))) :=
  Fus.back_aux hz h rfl

/-- Reflection: a representation of height `h` of `z` yields `z + 1 - 2⁻⁽ʰ⁺¹⁾`. -/
theorem Fus.shift {h : ℕ} {z : ℚ} (hz : Fus h z) : IsFusible (z + 1 - 1 / 2 ^ (h + 1)) := by
  induction hz with
  | zero =>
    have h1 := IsFusible.fuse 0 0 IsFusible.zero IsFusible.zero (by simp)
    have e : ((0 : ℚ) + 0 + 1) / 2 = 0 + 1 - 1 / 2 ^ (0 + 1) := by norm_num
    rwa [e] at h1
  | @fuse h k a b ha hb hk hab iha ihb =>
    obtain ⟨hlb, _⟩ := Fus.diff_bounds ha hb hk hab
    have hb1 := isFusible_add_one hb.isFusible
    have hpos : (0 : ℚ) < 1 / 2 ^ h := by positivity
    have hhalf : (1 : ℚ) / 2 ^ (h + 1) = (1 / 2 ^ h) / 2 := by
      rw [pow_succ]; field_simp
    have e : (a + b + 1) / 2 + 1 - 1 / 2 ^ (h + 1 + 1)
        = (a + 1 - 1 / 2 ^ (h + 1) + (b + 1) + 1) / 2 := by
      rw [pow_succ _ (h + 1)]; field_simp; ring
    rw [e]
    refine IsFusible.fuse _ _ iha hb1 ?_
    rw [abs_lt] at hab ⊢
    constructor <;> linarith

/-- The limit of the successors: a representation of height `h` of `z` yields `z + 2⁻ʰ`. -/
theorem Fus.top {h : ℕ} {z : ℚ} (hz : Fus h z) : IsFusible (z + 1 / 2 ^ h) := by
  induction hz with
  | zero =>
    have h1 := isFusible_add_one IsFusible.zero
    have e : (0 : ℚ) + 1 = 0 + 1 / 2 ^ 0 := by norm_num
    rwa [e] at h1
  | @fuse h k a b ha hb hk hab iha ihb =>
    obtain ⟨_, hub⟩ := Fus.diff_bounds ha hb hk hab
    have hpos : (0 : ℚ) < 1 / 2 ^ h := by positivity
    have e : (a + b + 1) / 2 + 1 / 2 ^ (h + 1) = (a + 1 / 2 ^ h + b + 1) / 2 := by
      rw [pow_succ]; field_simp; ring
    rw [e]
    rw [abs_lt] at hab
    rcases eq_or_lt_of_le (show a + 1 / 2 ^ h - b ≤ 1 by linarith) with heq | hlt
    · have e2 : (a + 1 / 2 ^ h + b + 1) / 2 = b + 1 := by linarith
      rw [e2]
      exact isFusible_add_one hb.isFusible
    · refine IsFusible.fuse _ _ iha hb.isFusible ?_
      rw [abs_lt]
      constructor <;> linarith

/-- The inductive core of `no_fus_gap`: descent on the distance to `x` measured in units of `2⁻ᴴ`. -/
theorem no_fus_gap_aux {h : ℕ} {x : ℚ} (hx : Fus h x) (hmax : ∀ k, Fus k x → k ≤ h) (H : ℕ) :
    ∀ n : ℕ, ∀ w : ℚ, ∀ k : ℕ, k ≤ H → Fus k w → x < w → w < x + n / 2 ^ H →
      w < x + 1 / 2 ^ (h + 1) → False := by
  intro n
  induction n with
  | zero =>
    intro w k _ _ h1 h2 _
    simp at h2
    linarith
  | succ n ih =>
    intro w k hk hw hxw hwn hwx'
    have hk2 : h + 2 ≤ k := by
      by_contra hlt
      have hk1 : k ≤ h + 1 := by omega
      have g1 := hw.grid_le hk1
      have g2 := hx.grid_le (show h ≤ h + 1 by omega)
      have := grid_step g2 g1 hxw
      linarith
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨⟨k₁, hk₁, ht⟩, ⟨k₂, hk₂, hs⟩⟩ := hw.back
    have g2 := hx.grid_le (show h ≤ k' + 1 by omega)
    have g3 := hw.grid
    have hstep := grid_step g2 g3 hxw
    have hge : x ≤ w - 1 / 2 ^ (k' + 1) := by linarith
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [← heq] at ht
      have := hmax k₁ ht
      omega
    · refine ih (w - 1 / 2 ^ (k' + 1)) k₂ (by omega) hs hlt ?_ ?_
      · have h1 : (1 : ℚ) / 2 ^ H ≤ 1 / 2 ^ (k' + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hk
        push_cast at hwn
        have h2 : ((n : ℚ) + 1) / 2 ^ H = n / 2 ^ H + 1 / 2 ^ H := by ring
        linarith
      · have h1 : (0 : ℚ) < 1 / 2 ^ (k' + 1) := by positivity
        linarith

/-- Paper Lemma 2.12, first half: if `h` is the maximum height of `x`, there is no fusible number
strictly between `x` and `x + 2⁻⁽ʰ⁺¹⁾`. -/
theorem no_fus_gap {h : ℕ} {x : ℚ} (hx : Fus h x) (hmax : ∀ k, Fus k x → k ≤ h) :
    ∀ w, IsFusible w → x < w → x + 1 / 2 ^ (h + 1) ≤ w := by
  intro w hw hxw
  by_contra hlt
  have hlt' : w < x + 1 / 2 ^ (h + 1) := not_le.mp hlt
  obtain ⟨H, hH⟩ := exists_fus hw
  refine no_fus_gap_aux hx hmax H (2 ^ H) w H le_rfl hH hxw ?_ hlt'
  push_cast
  have h1 : (2 : ℚ) ^ H / 2 ^ H = 1 := div_self (by positivity)
  have h2 : (1 : ℚ) / 2 ^ (h + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  linarith

/-- Paper Lemma 2.12, second half: the maximum height of the successor is `h + 1`. -/
theorem max_succ {h : ℕ} {x : ℚ} (hx : Fus h x) (hmax : ∀ k, Fus k x → k ≤ h) :
    ∀ k, Fus k (x + 1 / 2 ^ (h + 1)) → k ≤ h + 1 := by
  intro k hk
  by_contra hlt
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨-, ⟨k₂, -, hs⟩⟩ := hk.back
  have h1 : (1 : ℚ) / 2 ^ (k' + 1) < 1 / 2 ^ (h + 1) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have h2 : (0 : ℚ) < 1 / 2 ^ (k' + 1) := by positivity
  have := no_fus_gap hx hmax _ hs.isFusible (by linarith)
  linarith

/-- Paper Corollary 2.13: the `j`-th successor of `x` and its maximum height. -/
theorem chain {h : ℕ} {x : ℚ} (hx : Fus h x) (hmax : ∀ k, Fus k x → k ≤ h) (j : ℕ) :
    Fus (h + j) (x + 1 / 2 ^ h - 1 / 2 ^ (h + j)) ∧
      ∀ k, Fus k (x + 1 / 2 ^ h - 1 / 2 ^ (h + j)) → k ≤ h + j := by
  induction j with
  | zero =>
    have h0 : x + 1 / 2 ^ h - 1 / 2 ^ (h + 0) = x := by simp
    rw [h0]
    exact ⟨hx, hmax⟩
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h0 : x + 1 / 2 ^ h - 1 / 2 ^ (h + (j + 1)) =
        x + 1 / 2 ^ h - 1 / 2 ^ (h + j) + 1 / 2 ^ (h + j + 1) := by
      have h1 : (2 : ℚ) ^ (h + (j + 1)) = 2 * 2 ^ (h + j) := by ring
      have h2 : (2 : ℚ) ^ (h + j + 1) = 2 * 2 ^ (h + j) := by ring
      rw [h1, h2]
      field_simp
      ring
    rw [h0]
    exact ⟨ih1.fwd, max_succ ih1 ih2⟩

/-- Nothing else lives below the limit `x + 2⁻ʰ`. -/
theorem classify {h : ℕ} {x : ℚ} (hx : Fus h x) (hmax : ∀ k, Fus k x → k ≤ h) :
    ∀ a, IsFusible a → x < a → a < x + 1 / 2 ^ h → ∃ j : ℕ, a = x + 1 / 2 ^ h - 1 / 2 ^ (h + j) := by
  intro a ha hxa hax
  by_contra hne
  have hne' : ∀ j : ℕ, a ≠ x + 1 / 2 ^ h - 1 / 2 ^ (h + j) := fun j hj => hne ⟨j, hj⟩
  have hall : ∀ j : ℕ, x + 1 / 2 ^ h - 1 / 2 ^ (h + j) < a := by
    intro j
    induction j with
    | zero =>
      have h0 : x + 1 / 2 ^ h - 1 / 2 ^ (h + 0) = x := by simp
      rw [h0]
      exact hxa
    | succ j ih =>
      obtain ⟨c1, c2⟩ := chain hx hmax j
      have hstep := no_fus_gap c1 c2 a ha ih
      have h0 : x + 1 / 2 ^ h - 1 / 2 ^ (h + (j + 1)) =
          x + 1 / 2 ^ h - 1 / 2 ^ (h + j) + 1 / 2 ^ (h + j + 1) := by
        have h1 : (2 : ℚ) ^ (h + (j + 1)) = 2 * 2 ^ (h + j) := by ring
        have h2 : (2 : ℚ) ^ (h + j + 1) = 2 * 2 ^ (h + j) := by ring
        rw [h1, h2]
        field_simp
        ring
      rw [h0]
      exact lt_of_le_of_ne hstep (fun heq => hne' (j + 1) (by rw [h0]; exact heq.symm))
  have hpos : (0 : ℚ) < x + 1 / 2 ^ h - a := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℚ) < 1 by norm_num)
  have h1 : (1 : ℚ) / 2 ^ (h + n) ≤ (1 / 2) ^ n := by
    rw [one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have := hall n
  linarith

/-- A fusible number that has a successor has a maximum-height representation, and the gap to the
successor is `2⁻⁽ʰ⁺¹⁾`. -/
theorem exists_max {x y : ℚ} (fus_x : IsFusible x) (fus_y : IsFusible y) (lt : x < y)
    (nmem_Ioo : ∀ z, IsFusible z → z ∉ Set.Ioo x y) :
    ∃ h, Fus h x ∧ (∀ k, Fus k x → k ≤ h) ∧ y = x + 1 / 2 ^ (h + 1) := by
  have hnext : ∀ k, Fus k x → y ≤ x + 1 / 2 ^ (k + 1) := by
    intro k hk
    by_contra hlt
    have hlt' : x + 1 / 2 ^ (k + 1) < y := not_le.mp hlt
    have hpos : (0 : ℚ) < 1 / 2 ^ (k + 1) := by positivity
    exact nmem_Ioo _ hk.fwd.isFusible ⟨by linarith, hlt'⟩
  have hpos : (0 : ℚ) < y - x := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hpos (show (1 / 2 : ℚ) < 1 by norm_num)
  have hbound : ∀ k, Fus k x → k ≤ N := by
    intro k hk
    by_contra hlt
    have h1 : (1 : ℚ) / 2 ^ (k + 1) ≤ (1 / 2) ^ N := by
      rw [one_div_pow]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have := hnext k hk
    linarith
  obtain ⟨h0, hh0⟩ := exists_fus fus_x
  have hne : {k | Fus k x}.Nonempty := ⟨h0, hh0⟩
  have hbdd : BddAbove {k | Fus k x} := ⟨N, fun k hk => hbound k hk⟩
  have hmem : Fus (sSup {k | Fus k x}) x := Nat.sSup_mem hne hbdd
  have hmax : ∀ k, Fus k x → k ≤ sSup {k | Fus k x} := fun k hk => le_csSup hbdd hk
  refine ⟨sSup {k | Fus k x}, hmem, hmax, le_antisymm (hnext _ hmem) ?_⟩
  exact no_fus_gap hmem hmax y fus_y lt

/-- The explicit value of the `(k + 1)`-st successor in terms of the gap `2⁻⁽ʰ⁺¹⁾`. -/
theorem succ_formula (x : ℚ) (h k : ℕ) :
    x + (2 - 1 / 2 ^ k) * (x + 1 / 2 ^ (h + 1) - x) = x + 1 / 2 ^ h - 1 / 2 ^ (h + (k + 1)) := by
  have h1 : (2 : ℚ) ^ (h + 1) = 2 * 2 ^ h := by ring
  have h2 : (2 : ℚ) ^ (h + (k + 1)) = 2 * 2 ^ h * 2 ^ k := by ring
  rw [h1, h2]
  field_simp
  ring

/-- The statement of step H1. -/
theorem H1_statement : ∀ x y : ℚ, IsFusible x → IsFusible y → x < y →
    (∀ z, IsFusible z → z ∉ Set.Ioo x y) →
    IsFusible (2 * x + 1 - y) ∧ IsFusible (2 * y - x) ∧
    (∀ k : ℕ, IsFusible (x + (2 - 1 / 2 ^ k) * (y - x))) ∧
    (∀ a, IsFusible a → x < a → a < 2 * y - x → ∃ k : ℕ, a = x + (2 - 1 / 2 ^ k) * (y - x)) := by
  intro x y fus_x fus_y lt nmem_Ioo
  obtain ⟨h, hx, hmax, rfl⟩ := exists_max fus_x fus_y lt nmem_Ioo
  have e2 : 2 * (x + 1 / 2 ^ (h + 1)) - x = x + 1 / 2 ^ h := by
    have h1 : (2 : ℚ) ^ (h + 1) = 2 * 2 ^ h := by ring
    rw [h1]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : 2 * x + 1 - (x + 1 / 2 ^ (h + 1)) = x + 1 - 1 / 2 ^ (h + 1) := by ring
    rw [e1]
    exact hx.shift
  · rw [e2]
    exact hx.top
  · intro k
    rw [succ_formula]
    exact (chain hx hmax (k + 1)).1.isFusible
  · intro a ha hxa hax
    rw [e2] at hax
    obtain ⟨j, hj⟩ := classify hx hmax a ha hxa hax
    cases j with
    | zero =>
      have h0 : x + 1 / 2 ^ h - 1 / 2 ^ (h + 0) = x := by simp
      rw [h0] at hj
      linarith
    | succ k =>
      exact ⟨k, by rw [succ_formula]; exact hj⟩

end FusibleAux

theorem OMA.solution : OMA.R_FusibleNumber_conj_7_1_R1.H1 :=
  fun x y _ lt fus_x fus_y nmem => (FusibleAux.H1_statement x y fus_x fus_y lt nmem).1
