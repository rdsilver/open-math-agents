import FormalConjectures.Paper.FusibleNumber

/-!
# Reduction of the main conjecture on fusible numbers (Erickson–Nivasch–Xu, Conjecture 7.1)

Notation (for consecutive fusible numbers `x < y`, `m = y - x`):
`X k = x + (2 - 1 / 2 ^ k) * m` is the `(k+1)`-st successor of `x`, `2 * y - x = x + 2 * m` is the limit
of these successors, and `ℓ n = y + 1 - m / 2 ^ n`. The conjecture says: if `q ∈ [ℓ n, ℓ (n + 1))` is
fusible then `2 * q - 1 - X n` is fusible, i.e. `q = X n ~ z` with `z` fusible.

Every fusible `q` in that interval is `a ~ b` with `y ≤ a ≤ b` fusible, and the conjecture is the
statement that the pair `(a, b)` can always be exchanged for the pair `(X n, a + b - X n)`.

* `H1` (the structure of the successors of `x`, paper Lemma 2.12 / Corollary 2.13 and a reflection):
  `2 * x + 1 - y`, `2 * y - x` and all `X k` are fusible, and the `X k` are the only fusible numbers
  strictly between `x` and `2 * y - x`.
* `H2` (exchange at a limit base): if `x` is not the successor of a fusible number, the exchange holds
  when the left part `a` lies in `(X n, 2 * y - x]` and `b` lies below `x + 1 - m / 2 ^ n`.
* `H3` (descent below the limit): if `2 * y - x < a ≤ b`, the pair `(a, b)` can be exchanged for a pair
  `(c, a + b - c)` of fusible numbers whose left part `c` lies in `[X n, 2 * y - x]`.

`main` proves the conjecture from these: left parts `a = X k` with `k < n` are handled by induction on
`n`, the endpoints `q = ℓ n` by `H1`, left parts `X k` with `k > n` whose right part lies in
`[x + 1 - m / 2 ^ n, x + 1)` by iterating the case `a = 2 * y - x`, and bases `x` that are successors
inherit everything `H2` would give from the conjecture at the predecessor base (induction on the size
of the gap).
-/

namespace OMA.R_FusibleNumber_conj_7_1_R1

/-- The successors of `x`: for consecutive fusible `x < y`, the numbers `2 * x + 1 - y`, `2 * y - x` and
`x + (2 - 1 / 2 ^ k) * (y - x)` are fusible, and the latter are the only fusible numbers in
`(x, 2 * y - x)`. -/
def H1 : Prop :=
  ∀ x y : ℚ, FusibleNumber.IsFusible x → FusibleNumber.IsFusible y → x < y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    FusibleNumber.IsFusible (2 * x + 1 - y) ∧ FusibleNumber.IsFusible (2 * y - x) ∧
    (∀ k : ℕ, FusibleNumber.IsFusible (x + (2 - 1 / 2 ^ k) * (y - x))) ∧
    (∀ a, FusibleNumber.IsFusible a → x < a → a < 2 * y - x →
      ∃ k : ℕ, a = x + (2 - 1 / 2 ^ k) * (y - x))

/-- Exchange at a limit base: `x` has no predecessor, the left part `a` is a later successor of `x`
or their limit, and `b` lies below `x + 1 - (y - x) / 2 ^ n`. -/
def H2 : Prop :=
  ∀ (x y a b : ℚ) (n : ℕ), FusibleNumber.IsFusible x → FusibleNumber.IsFusible y → x < y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    (∀ w, FusibleNumber.IsFusible w → w < x → ∃ v, FusibleNumber.IsFusible v ∧ w < v ∧ v < x) →
    FusibleNumber.IsFusible a → FusibleNumber.IsFusible b → |a - b| < 1 →
    x + (2 - 1 / 2 ^ n) * (y - x) < a → a ≤ 2 * y - x → b < x + 1 - (y - x) / 2 ^ n →
    (a + b + 1) / 2 ∈ Set.Ioo (y + 1 - (y - x) / 2 ^ n) (y + 1 - (y - x) / 2 ^ (n + 1)) →
    FusibleNumber.IsFusible (a + b - x - (2 - 1 / 2 ^ n) * (y - x))

/-- Descent below the limit of the successors: if both parts lie above `2 * y - x`, the same number
is `c ~ (a + b - c)` for fusible numbers `c` and `a + b - c` with
`x + (2 - 1 / 2 ^ n) * (y - x) ≤ c ≤ 2 * y - x`. -/
def H3 : Prop :=
  ∀ (x y a b : ℚ) (n : ℕ), FusibleNumber.IsFusible x → FusibleNumber.IsFusible y → x < y →
    (∀ z, FusibleNumber.IsFusible z → z ∉ Set.Ioo x y) →
    FusibleNumber.IsFusible a → FusibleNumber.IsFusible b → |a - b| < 1 →
    2 * y - x < a → a ≤ b →
    (a + b + 1) / 2 ∈ Set.Ioo (y + 1 - (y - x) / 2 ^ n) (y + 1 - (y - x) / 2 ^ (n + 1)) →
    ∃ c, FusibleNumber.IsFusible c ∧ x + (2 - 1 / 2 ^ n) * (y - x) ≤ c ∧ c ≤ 2 * y - x ∧
      FusibleNumber.IsFusible (a + b - c)

open FusibleNumber

/- ### Elementary facts -/

theorem fus_nonneg {z : ℚ} (hz : IsFusible z) : 0 ≤ z := by
  induction hz with
  | zero => exact le_refl 0
  | fuse a b _ _ _ iha ihb => linarith

theorem fus_add_half {z : ℚ} (hz : IsFusible z) : IsFusible (z + 1 / 2) := by
  have h := IsFusible.fuse z z hz hz (by simp)
  have e : (z + z + 1) / 2 = z + 1 / 2 := by ring
  rwa [e] at h

/-- A nonzero fusible number is `a ~ b` with `a ≤ b`. -/
theorem fus_rep {q : ℚ} (hq : IsFusible q) (h0 : q ≠ 0) :
    ∃ a b, IsFusible a ∧ IsFusible b ∧ |a - b| < 1 ∧ a ≤ b ∧ q = (a + b + 1) / 2 := by
  cases hq with
  | zero => exact absurd rfl h0
  | fuse a b ha hb hab =>
    rcases le_total a b with h | h
    · exact ⟨a, b, ha, hb, hab, h, rfl⟩
    · exact ⟨b, a, hb, ha, by rwa [abs_sub_comm], h, by ring⟩

/-- The gap to the successor is at most `1 / 2`. -/
theorem gap_le_half {x m : ℚ} (hx : IsFusible x)
    (hgap : ∀ z, IsFusible z → z ∉ Set.Ioo x (x + m)) : m ≤ 1 / 2 := by
  by_contra h
  have h' : 1 / 2 < m := not_le.mp h
  exact hgap (x + 1 / 2) (fus_add_half hx) ⟨by linarith, by linarith⟩

/- ### One base `x < x + m` -/

/-- The left endpoints `x + 1 - m / 2 ^ n` of the windows below `x + 1`. -/
theorem ladder {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m) (hm : m ≤ 1 / 2)
    (S1 : IsFusible (x + 1 - m)) (n : ℕ) : IsFusible (x + 1 - m / 2 ^ n) := by
  induction n with
  | zero =>
    have e : x + 1 - m / 2 ^ 0 = x + 1 - m := by rw [pow_zero, div_one]
    rw [e]
    exact S1
  | succ n ih =>
    have hp : (0 : ℚ) < 2 ^ n := by positivity
    have hd0 : 0 < m / 2 ^ n := div_pos hm0 hp
    have hp1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hd1 : m / 2 ^ n ≤ m := div_le_self hm0.le hp1
    have hd : m / 2 ^ (n + 1) = m / 2 ^ n / 2 := by rw [pow_succ]; field_simp
    have hab : |x - (x + 1 - m / 2 ^ n)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have h := IsFusible.fuse x (x + 1 - m / 2 ^ n) hx ih hab
    have e : (x + (x + 1 - m / 2 ^ n) + 1) / 2 = x + 1 - m / 2 ^ (n + 1) := by
      rw [hd]
      ring
    rwa [e] at h

/-- The octave shift on the half-open octave, from the open one and the ladder. -/
theorem shift_closed {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m) (hm : m ≤ 1 / 2)
    (S1 : IsFusible (x + 1 - m))
    (G : ∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) < w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n)) :
    ∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) ≤ w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n) := by
  intro n w hw h1 h2
  rcases eq_or_lt_of_le h1 with h | h
  · have e : w + m / 2 ^ n = x + 1 - m / 2 ^ n := by
      rw [← h]
      ring
    rw [e]
    exact ladder hx hm0 hm S1 n
  · exact G n w hw h h2

/-- Iterating the octave shift: the bottom `2 ^ (-j)` part of `[x + 1 - m / 2 ^ n, x + 1)` moves to its top. -/
theorem iter_up {x m : ℚ} (hm0 : 0 < m)
    (Gc : ∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) ≤ w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n)) (n j : ℕ) :
    ∀ w : ℚ, IsFusible w → x + 1 - m / 2 ^ n ≤ w → w < x + 1 - m / 2 ^ n + m / 2 ^ (n + j) →
      IsFusible (w + (m / 2 ^ n - m / 2 ^ (n + j))) := by
  induction j with
  | zero =>
    intro w hw _ _
    have e : w + (m / 2 ^ n - m / 2 ^ (n + 0)) = w := by
      rw [add_zero, sub_self, add_zero]
    rw [e]
    exact hw
  | succ j ih =>
    intro w hw h1 h2
    rw [← add_assoc] at h2
    rw [← add_assoc]
    have hp : (0 : ℚ) < 2 ^ (n + j + 1) := by positivity
    have hd0 : 0 < m / 2 ^ (n + j + 1) := div_pos hm0 hp
    have hd : m / 2 ^ (n + j) = 2 * (m / 2 ^ (n + j + 1)) := by
      rw [pow_succ]
      field_simp
    have hw1 : IsFusible (w + (m / 2 ^ n - m / 2 ^ (n + j))) := by
      apply ih w hw h1
      rw [hd]
      linarith
    have hlo : x + 1 - 2 * (m / 2 ^ (n + j + 1)) ≤ w + (m / 2 ^ n - m / 2 ^ (n + j)) := by
      rw [hd]
      linarith
    have hhi : w + (m / 2 ^ n - m / 2 ^ (n + j)) < x + 1 - m / 2 ^ (n + j + 1) := by
      rw [hd]
      linarith
    have h := Gc (n + j + 1) (w + (m / 2 ^ n - m / 2 ^ (n + j))) hw1 hlo hhi
    have e : w + (m / 2 ^ n - m / 2 ^ (n + j)) + m / 2 ^ (n + j + 1)
        = w + (m / 2 ^ n - m / 2 ^ (n + j + 1)) := by
      rw [hd]
      ring
    rwa [e] at h

/-- `m / 2 ^ (n + 1)` is half of `m / 2 ^ n`. -/
theorem core_half (m : ℚ) (n : ℕ) : m / 2 ^ (n + 1) = m / 2 ^ n / 2 := by
  rw [pow_succ]; field_simp

/-- The numbers `m / 2 ^ n` decrease. -/
theorem core_anti {m : ℚ} (hm0 : 0 < m) {k n : ℕ} (h : k ≤ n) : m / 2 ^ n ≤ m / 2 ^ k := by
  apply div_le_div_of_nonneg_left hm0.le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) h

/-- The `n`-th successor in expanded form. -/
theorem core_expand (m : ℚ) (n : ℕ) : (2 - 1 / 2 ^ n) * m = 2 * m - m / 2 ^ n := by
  ring

/-- Left part `x + m` (the tame case): the right part lies in the previous window, and the
conjecture there gives the exchange. -/
theorem core_tame {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m) (hm : m ≤ 1 / 2) (n : ℕ) (b : ℚ)
    (hb : IsFusible b)
    (ih : ∀ q : ℚ, IsFusible q → x + m + 1 - m / 2 ^ n ≤ q → q < x + m + 1 - m / 2 ^ (n + 1) →
      IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m))
    (hlo : x + 1 - 2 * (m / 2 ^ (n + 1)) + m < b) (hhi : b < x + 1 - m / 2 ^ (n + 1) + m) :
    IsFusible (b + (m / 2 ^ (n + 1) - m)) := by
  have hds : m / 2 ^ (n + 1) = m / 2 ^ n / 2 := core_half m n
  have hE : (2 - 1 / 2 ^ n) * m = 2 * m - m / 2 ^ n := core_expand m n
  have hdn : 0 < m / 2 ^ n := by positivity
  have hdle : m / 2 ^ n ≤ m := by simpa using core_anti hm0 (Nat.zero_le n)
  have hz := ih b hb (by linarith) (by linarith)
  rw [hE] at hz
  have hf := IsFusible.fuse x _ hx hz (by rw [abs_lt]; constructor <;> linarith)
  have e : (x + (2 * b - 1 - x - (2 * m - m / 2 ^ n)) + 1) / 2 = b + (m / 2 ^ (n + 1) - m) := by
    rw [hds]; ring
  rwa [e] at hf

/-- Left part `x + (2 - 1 / 2 ^ k) * m` with `1 ≤ k < n`: the right part lies in the window `0`;
the conjecture there, the iterated octave shift and one more octave shift give the exchange. -/
theorem core_mid {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m) (hm : m ≤ 1 / 2)
    (G : ∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) < w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n))
    (Gc : ∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) ≤ w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n))
    (n j : ℕ) (hjn : 1 + j < n) (b : ℚ) (hb : IsFusible b)
    (ih0 : ∀ q : ℚ, IsFusible q → x + m + 1 - m / 2 ^ 0 ≤ q → q < x + m + 1 - m / 2 ^ (0 + 1) →
      IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ 0) * m))
    (hlo : x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ (1 + j) < b)
    (hhi : b < x + 1 - m / 2 ^ n + m / 2 ^ (1 + j)) :
    IsFusible (b + (m / 2 ^ n - m / 2 ^ (1 + j))) := by
  have h0 : m / 2 ^ 0 = m := by simp
  have h1 : m / 2 ^ (0 + 1) = m / 2 := by simp
  have h1' : m / 2 ^ 1 = m / 2 := by simp
  have hE0 : (2 - 1 / 2 ^ 0) * m = m := by norm_num
  have hdn : 0 < m / 2 ^ n := by positivity
  have hdk : 0 < m / 2 ^ (1 + j) := by positivity
  have hk1 : m / 2 ^ (1 + j) ≤ m / 2 := by
    have h := core_anti hm0 (Nat.le_add_right 1 j)
    rwa [h1'] at h
  have hk2 : 2 * (m / 2 ^ n) ≤ m / 2 ^ (1 + j) := by
    have h := core_anti hm0 (show 1 + j + 1 ≤ n from hjn)
    have h' := core_half m (1 + j)
    linarith
  have hz := ih0 b hb (by rw [h0]; linarith) (by rw [h1]; linarith)
  rw [hE0] at hz
  have hf := IsFusible.fuse x _ hx hz (by rw [abs_lt]; constructor <;> linarith)
  have e : (x + (2 * b - 1 - x - m) + 1) / 2 = b - m / 2 := by ring
  rw [e] at hf
  have hw2 := iter_up hm0 Gc 1 j (b - m / 2) hf (by rw [h1']; linarith) (by rw [h1']; linarith)
  rw [h1'] at hw2
  have hg := G n _ hw2 (by linarith) (by linarith)
  have e2 : b - m / 2 + (m / 2 - m / 2 ^ (1 + j)) + m / 2 ^ n =
      b + (m / 2 ^ n - m / 2 ^ (1 + j)) := by ring
  rwa [e2] at hg

/-- The conjecture at one base, given the two shift principles `G`, `UL` and the descent `B` at that
base. -/
theorem core {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m) (hy : IsFusible (x + m))
    (hgap : ∀ z, IsFusible z → z ∉ Set.Ioo x (x + m))
    (S1 : IsFusible (x + 1 - m))
    (S3 : ∀ a, IsFusible a → x < a → a < x + 2 * m → ∃ k : ℕ, a = x + (2 - 1 / 2 ^ k) * m)
    (G : ∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) < w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n))
    (UL : ∀ (n k : ℕ) (b : ℚ), n < k → IsFusible b → x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ k < b →
      b < x + 1 - m / 2 ^ n → IsFusible (b + (m / 2 ^ n - m / 2 ^ k)))
    (B : ∀ (n : ℕ) (a b : ℚ), IsFusible a → IsFusible b → |a - b| < 1 → x + 2 * m < a → a ≤ b →
      x + m + 1 - m / 2 ^ n < (a + b + 1) / 2 → (a + b + 1) / 2 < x + m + 1 - m / 2 ^ (n + 1) →
      ∃ c, IsFusible c ∧ x + (2 - 1 / 2 ^ n) * m ≤ c ∧ c ≤ x + 2 * m ∧ IsFusible (a + b - c)) :
    ∀ (n : ℕ) (q : ℚ), IsFusible q → x + m + 1 - m / 2 ^ n ≤ q → q < x + m + 1 - m / 2 ^ (n + 1) →
      IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) := by
  have _hy : IsFusible (x + m) := hy
  have hm : m ≤ 1 / 2 := gap_le_half hx hgap
  have Gc := shift_closed hx hm0 hm S1 G
  have L := ladder hx hm0 hm S1
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih q hq hlo hhi
  have hdn : 0 < m / 2 ^ n := by positivity
  have hdle : m / 2 ^ n ≤ m := by simpa using core_anti hm0 (Nat.zero_le n)
  have hds : m / 2 ^ (n + 1) = m / 2 ^ n / 2 := core_half m n
  have hE : (2 - 1 / 2 ^ n) * m = 2 * m - m / 2 ^ n := core_expand m n
  rw [hE]
  rcases eq_or_lt_of_le hlo with heq | hlt
  · -- the left endpoint of the window
    have e : 2 * q - 1 - x - (2 * m - m / 2 ^ n) = x + 1 - m / 2 ^ n := by
      rw [← heq]; ring
    rw [e]
    exact L n
  · have hx0 : 0 ≤ x := fus_nonneg hx
    have hq0 : q ≠ 0 := by
      intro h
      linarith
    obtain ⟨a, b, ha, hb, hab, hle, hqe⟩ := fus_rep hq hq0
    obtain ⟨hab1, hab2⟩ := abs_lt.mp hab
    have hxa : x < a := by linarith
    have e : 2 * q - 1 - x - (2 * m - m / 2 ^ n) = a + b - x - (2 * m - m / 2 ^ n) := by
      rw [hqe]; ring
    rw [e]
    rcases lt_trichotomy a (x + 2 * m) with h1 | h1 | h1
    · -- the left part is a successor `x + (2 - 1 / 2 ^ k) * m` of `x`
      obtain ⟨k, hk⟩ := S3 a ha hxa h1
      rw [core_expand m k] at hk
      have e2 : a + b - x - (2 * m - m / 2 ^ n) = b + (m / 2 ^ n - m / 2 ^ k) := by
        rw [hk]; ring
      rw [e2]
      have hblo : x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ k < b := by linarith
      have hbhi : b < x + 1 - m / 2 ^ n + m / 2 ^ k := by linarith
      rcases lt_trichotomy k n with hkn | hkn | hkn
      · rcases Nat.eq_zero_or_pos k with hk0 | hkpos
        · subst hk0
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          have h0 : m / 2 ^ 0 = m := by simp
          rw [h0] at hblo hbhi ⊢
          exact core_tame hx hm0 hm n' b hb (ih n' (Nat.lt_succ_self n')) hblo hbhi
        · obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
          exact core_mid hx hm0 hm G Gc n j hkn b hb (ih 0 (by omega)) hblo hbhi
      · subst hkn
        have e3 : b + (m / 2 ^ k - m / 2 ^ k) = b := by ring
        rw [e3]
        exact hb
      · by_cases hbb : b < x + 1 - m / 2 ^ n
        · exact UL n k b hkn hb hblo hbb
        · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
          exact iter_up hm0 Gc n j b hb (not_lt.mp hbb) hbhi
    · -- the left part is the limit `x + 2 * m` of the successors
      have e2 : a + b - x - (2 * m - m / 2 ^ n) = b + m / 2 ^ n := by
        rw [h1]; ring
      rw [e2]
      exact G n b hb (by linarith) (by linarith)
    · -- the left part lies beyond the limit: descend to a left part `c` at or below the limit
      have hqlo : x + m + 1 - m / 2 ^ n < (a + b + 1) / 2 := by rw [← hqe]; exact hlt
      have hqhi : (a + b + 1) / 2 < x + m + 1 - m / 2 ^ (n + 1) := by rw [← hqe]; exact hhi
      obtain ⟨c, hc, hclo, hchi, hcb⟩ := B n a b ha hb hab h1 hle hqlo hqhi
      rw [hE] at hclo
      rcases eq_or_lt_of_le hchi with hceq | hclt
      · -- `c` is the limit `x + 2 * m`
        subst hceq
        have e2 : a + b - x - (2 * m - m / 2 ^ n) = a + b - (x + 2 * m) + m / 2 ^ n := by ring
        rw [e2]
        exact G n _ hcb (by linarith) (by linarith)
      · -- `c` is a successor `x + (2 - 1 / 2 ^ k) * m` with `n ≤ k`
        obtain ⟨k, hk⟩ := S3 c hc (by linarith) hclt
        rw [core_expand m k] at hk
        subst hk
        have hdk : 0 < m / 2 ^ k := by positivity
        have hkn : n ≤ k := by
          by_contra hcon
          have h1' := core_anti hm0 (show k + 1 ≤ n by omega)
          have h2' := core_half m k
          linarith
        have e2 : a + b - x - (2 * m - m / 2 ^ n) =
            a + b - (x + (2 * m - m / 2 ^ k)) + (m / 2 ^ n - m / 2 ^ k) := by ring
        rw [e2]
        have hblo : x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ k < a + b - (x + (2 * m - m / 2 ^ k)) := by
          linarith
        have hbhi : a + b - (x + (2 * m - m / 2 ^ k)) < x + 1 - m / 2 ^ n + m / 2 ^ k := by
          linarith
        rcases eq_or_lt_of_le hkn with hkeq | hklt
        · have e3 : a + b - (x + (2 * m - m / 2 ^ k)) + (m / 2 ^ n - m / 2 ^ k) =
              a + b - (x + (2 * m - m / 2 ^ k)) := by rw [hkeq]; ring
          rw [e3]
          exact hcb
        · by_cases hbb : a + b - (x + (2 * m - m / 2 ^ k)) < x + 1 - m / 2 ^ n
          · exact UL n k _ hklt hcb hblo hbb
          · obtain ⟨j, rfl⟩ : ∃ j, k = n + j := ⟨k - n, by omega⟩
            exact iter_up hm0 Gc n j _ hcb (not_lt.mp hbb) hbhi

/- ### Where the exchange principles come from -/

/-- The steps `m / 2 ^ k < m / 2 ^ n ≤ m` for `n < k`. -/
theorem step_lt {m : ℚ} (hm0 : 0 < m) {n k : ℕ} (hnk : n < k) :
    0 < m / 2 ^ k ∧ m / 2 ^ k < m / 2 ^ n ∧ m / 2 ^ n ≤ m := by
  have hpn : (0 : ℚ) < 2 ^ n := by positivity
  have hpk : (0 : ℚ) < 2 ^ k := by positivity
  have h1 : (1 : ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hlt : (2 : ℚ) ^ n < 2 ^ k := pow_lt_pow_right₀ (by norm_num) hnk
  exact ⟨div_pos hm0 hpk, div_lt_div_of_pos_left hm0 hpn hlt, div_le_self hm0.le h1⟩

/-- `H2` at the base `x < x + m`, with the gap `x + m - x` simplified to `m`. -/
theorem limit_exchange (h2 : H2) {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m)
    (hy : IsFusible (x + m)) (hgap : ∀ z, IsFusible z → z ∉ Set.Ioo x (x + m))
    (hlim : ∀ w, IsFusible w → w < x → ∃ v, IsFusible v ∧ w < v ∧ v < x) :
    ∀ (a b : ℚ) (n : ℕ), IsFusible a → IsFusible b → |a - b| < 1 →
      x + 2 * m - m / 2 ^ n < a → a ≤ x + 2 * m → b < x + 1 - m / 2 ^ n →
      x + m + 1 - m / 2 ^ n < (a + b + 1) / 2 → (a + b + 1) / 2 < x + m + 1 - m / 2 ^ (n + 1) →
      IsFusible (a + b - x - (2 * m - m / 2 ^ n)) := by
  intro a b n ha hb hab ha1 ha2 hb1 hq1 hq2
  have h := h2 x (x + m) a b n hx hy (by linarith) hgap hlim ha hb hab
  have e : x + m - x = m := by ring
  have eX : (2 - 1 / 2 ^ n : ℚ) * m = 2 * m - m / 2 ^ n := by ring
  rw [e, eX] at h
  exact h (by linarith) (by linarith) hb1 ⟨hq1, hq2⟩

/-- At a base without predecessor they are instances of `H2`. -/
theorem providers_limit (h2 : H2) {x m : ℚ} (hx : IsFusible x) (hm0 : 0 < m) (hm : m ≤ 1 / 2)
    (hy : IsFusible (x + m)) (hgap : ∀ z, IsFusible z → z ∉ Set.Ioo x (x + m))
    (hlim : ∀ w, IsFusible w → w < x → ∃ v, IsFusible v ∧ w < v ∧ v < x)
    (S2 : IsFusible (x + 2 * m)) (S4 : ∀ k : ℕ, IsFusible (x + (2 - 1 / 2 ^ k) * m)) :
    (∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) < w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n)) ∧
    (∀ (n k : ℕ) (b : ℚ), n < k → IsFusible b → x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ k < b →
      b < x + 1 - m / 2 ^ n → IsFusible (b + (m / 2 ^ n - m / 2 ^ k))) := by
  have key := limit_exchange h2 hx hm0 hy hgap hlim
  constructor
  · intro n w hw hw1 hw2
    have hpn : (0 : ℚ) < 2 ^ n := by positivity
    have hd0 : 0 < m / 2 ^ n := div_pos hm0 hpn
    have hd1 : m / 2 ^ n ≤ m := div_le_self hm0.le (one_le_pow₀ (by norm_num))
    have hd : m / 2 ^ (n + 1) = m / 2 ^ n / 2 := by ring
    have hab : |x + 2 * m - w| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have h := key (x + 2 * m) w n S2 hw hab (by linarith) le_rfl hw2 (by linarith)
      (by rw [hd]; linarith)
    have e : x + 2 * m + w - x - (2 * m - m / 2 ^ n) = w + m / 2 ^ n := by ring
    rwa [e] at h
  · intro n k b hnk hb hb1 hb2
    obtain ⟨hk0, hkn, hd1⟩ := step_lt hm0 hnk
    have hd : m / 2 ^ (n + 1) = m / 2 ^ n / 2 := by ring
    have eXk : (2 - 1 / 2 ^ k : ℚ) * m = 2 * m - m / 2 ^ k := by ring
    have ha := S4 k
    rw [eXk] at ha
    have hab : |x + (2 * m - m / 2 ^ k) - b| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have h := key (x + (2 * m - m / 2 ^ k)) b n ha hb hab (by linarith) (by linarith) hb2
      (by linarith) (by rw [hd]; linarith)
    have e : x + (2 * m - m / 2 ^ k) + b - x - (2 * m - m / 2 ^ n) =
        b + (m / 2 ^ n - m / 2 ^ k) := by ring
    rwa [e] at h

/-- At a base `x` whose predecessor is `x - 2 * m` they follow from the conjecture at the base
`x - 2 * m < x` (whose gap is `2 * m`). -/
theorem providers_succ {x m : ℚ} (hm0 : 0 < m) (hm : m ≤ 1 / 4)
    (S2 : IsFusible (x + 2 * m)) (S4 : ∀ k : ℕ, IsFusible (x + (2 - 1 / 2 ^ k) * m))
    (Ppred : ∀ (n : ℕ) (q : ℚ), IsFusible q → x + 1 - 2 * m / 2 ^ n ≤ q →
      q < x + 1 - 2 * m / 2 ^ (n + 1) →
      IsFusible (2 * q - 1 - (x - 2 * m) - (2 - 1 / 2 ^ n) * (2 * m))) :
    (∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) < w → w < x + 1 - m / 2 ^ n →
      IsFusible (w + m / 2 ^ n)) ∧
    (∀ (n k : ℕ) (b : ℚ), n < k → IsFusible b → x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ k < b →
      b < x + 1 - m / 2 ^ n → IsFusible (b + (m / 2 ^ n - m / 2 ^ k))) := by
  have key : ∀ (n : ℕ) (q : ℚ), IsFusible q → x + 1 - 2 * (m / 2 ^ n) ≤ q →
      q < x + 1 - m / 2 ^ n → IsFusible (2 * q - 1 - x - 2 * m + 2 * (m / 2 ^ n)) := by
    intro n q hq hq1 hq2
    have e1 : 2 * m / 2 ^ n = 2 * (m / 2 ^ n) := by ring
    have e2 : 2 * m / 2 ^ (n + 1) = m / 2 ^ n := by ring
    have h := Ppred n q hq (by rw [e1]; exact hq1) (by rw [e2]; exact hq2)
    have e : 2 * q - 1 - (x - 2 * m) - (2 - 1 / 2 ^ n) * (2 * m) =
        2 * q - 1 - x - 2 * m + 2 * (m / 2 ^ n) := by ring
    rwa [e] at h
  constructor
  · intro n w hw hw1 hw2
    have hpn : (0 : ℚ) < 2 ^ n := by positivity
    have hd0 : 0 < m / 2 ^ n := div_pos hm0 hpn
    have hd1 : m / 2 ^ n ≤ m := div_le_self hm0.le (one_le_pow₀ (by norm_num))
    have hz := key n w hw hw1.le hw2
    have hab : |x + 2 * m - (2 * w - 1 - x - 2 * m + 2 * (m / 2 ^ n))| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have h := IsFusible.fuse _ _ S2 hz hab
    have e : (x + 2 * m + (2 * w - 1 - x - 2 * m + 2 * (m / 2 ^ n)) + 1) / 2 =
        w + m / 2 ^ n := by ring
    rwa [e] at h
  · intro n k b hnk hb hb1 hb2
    obtain ⟨hk0, hkn, hd1⟩ := step_lt hm0 hnk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hz := key n b hb (by linarith) hb2
    have eXk : (2 - 1 / 2 ^ k' : ℚ) * m = 2 * m - 2 * (m / 2 ^ (k' + 1)) := by ring
    have ha := S4 k'
    rw [eXk] at ha
    have hab : |x + (2 * m - 2 * (m / 2 ^ (k' + 1))) -
        (2 * b - 1 - x - 2 * m + 2 * (m / 2 ^ n))| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have h := IsFusible.fuse _ _ ha hz hab
    have e : (x + (2 * m - 2 * (m / 2 ^ (k' + 1))) +
        (2 * b - 1 - x - 2 * m + 2 * (m / 2 ^ n)) + 1) / 2 =
        b + (m / 2 ^ n - m / 2 ^ (k' + 1)) := by ring
    rwa [e] at h

/-- The gap halves from a fusible number to its successor. -/
theorem pred_gap (h1 : H1) {x' x y : ℚ} (hx' : IsFusible x') (hx : IsFusible x) (hy : IsFusible y)
    (lt' : x' < x) (lt : x < y) (hgap' : ∀ z, IsFusible z → z ∉ Set.Ioo x' x)
    (hgap : ∀ z, IsFusible z → z ∉ Set.Ioo x y) : x - x' = 2 * (y - x) := by
  obtain ⟨-, -, S4', S3'⟩ := h1 x' x hx' hx lt' hgap'
  have hs := S4' 1
  have e1 : x' + (2 - 1 / 2 ^ 1 : ℚ) * (x - x') = x + (x - x') / 2 := by ring
  rw [e1] at hs
  have hle : y ≤ x + (x - x') / 2 := by
    by_contra hcon
    exact hgap _ hs ⟨by linarith, not_le.mp hcon⟩
  obtain ⟨k, hk⟩ := S3' y hy (by linarith) (by linarith)
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    have hyx : y = x := by rw [hk]; ring
    exact absurd hyx (ne_of_gt lt)
  · have h2k : (2 : ℚ) ≤ 2 ^ k := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hpos
    have hinv : (1 : ℚ) / 2 ^ k ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2k
    have hmul : (1 / 2 ^ k : ℚ) * (x - x') ≤ 1 / 2 * (x - x') :=
      mul_le_mul_of_nonneg_right hinv (by linarith)
    have hk' : y = x' + 2 * (x - x') - 1 / 2 ^ k * (x - x') := by rw [hk]; ring
    linarith

/-- The conjecture at every base, by induction on the size of the gap. -/
theorem all (h1 : H1) (h2 : H2) (h3 : H3) : ∀ (N : ℕ) (x m : ℚ), IsFusible x → 0 < m → 1 / 2 ^ N ≤ m →
    IsFusible (x + m) → (∀ z, IsFusible z → z ∉ Set.Ioo x (x + m)) →
    ∀ (n : ℕ) (q : ℚ), IsFusible q → x + m + 1 - m / 2 ^ n ≤ q → q < x + m + 1 - m / 2 ^ (n + 1) →
      IsFusible (2 * q - 1 - x - (2 - 1 / 2 ^ n) * m) := by
  intro N
  induction N with
  | zero =>
    intro x m hx hm0 hN hy hgap
    have hm : m ≤ 1 / 2 := gap_le_half hx hgap
    have e0 : (1 : ℚ) / 2 ^ 0 = 1 := by norm_num
    rw [e0] at hN
    exfalso
    linarith
  | succ N ih =>
    intro x m hx hm0 hN hy hgap
    have hm : m ≤ 1 / 2 := gap_le_half hx hgap
    have hlt : x < x + m := by linarith
    have e1 : 2 * x + 1 - (x + m) = x + 1 - m := by ring
    have e2 : 2 * (x + m) - x = x + 2 * m := by ring
    have e3 : x + m - x = m := by ring
    obtain ⟨S1, S2, S4, S3⟩ := h1 x (x + m) hx hy hlt hgap
    rw [e1] at S1
    rw [e2] at S2
    rw [e3] at S4
    rw [e2, e3] at S3
    have B : ∀ (n : ℕ) (a b : ℚ), IsFusible a → IsFusible b → |a - b| < 1 → x + 2 * m < a →
        a ≤ b → x + m + 1 - m / 2 ^ n < (a + b + 1) / 2 →
        (a + b + 1) / 2 < x + m + 1 - m / 2 ^ (n + 1) →
        ∃ c, IsFusible c ∧ x + (2 - 1 / 2 ^ n) * m ≤ c ∧ c ≤ x + 2 * m ∧
          IsFusible (a + b - c) := by
      intro n a b ha hb hab ha1 hab' hq1 hq2
      have h := h3 x (x + m) a b n hx hy hlt hgap ha hb hab (by linarith) hab'
      rw [e3, e2] at h
      exact h ⟨hq1, hq2⟩
    have prov : (∀ (n : ℕ) (w : ℚ), IsFusible w → x + 1 - 2 * (m / 2 ^ n) < w →
        w < x + 1 - m / 2 ^ n → IsFusible (w + m / 2 ^ n)) ∧
        (∀ (n k : ℕ) (b : ℚ), n < k → IsFusible b → x + 1 - 2 * (m / 2 ^ n) + m / 2 ^ k < b →
        b < x + 1 - m / 2 ^ n → IsFusible (b + (m / 2 ^ n - m / 2 ^ k))) := by
      by_cases hp : ∃ x', IsFusible x' ∧ x' < x ∧ ∀ z, IsFusible z → z ∉ Set.Ioo x' x
      · obtain ⟨x', hx', lt', hgap'⟩ := hp
        have hpg := pred_gap h1 hx' hx hy lt' hlt hgap' hgap
        have ex' : x' = x - 2 * m := by linarith
        subst ex'
        have e4 : x - 2 * m + 2 * m = x := by ring
        have hy' : IsFusible (x - 2 * m + 2 * m) := by rw [e4]; exact hx
        have hgap'' : ∀ z, IsFusible z → z ∉ Set.Ioo (x - 2 * m) (x - 2 * m + 2 * m) := by
          rw [e4]; exact hgap'
        have hN' : 1 / 2 ^ N ≤ 2 * m := by
          have e5 : (1 : ℚ) / 2 ^ (N + 1) = 1 / 2 ^ N / 2 := by ring
          rw [e5] at hN
          linarith
        have hm4 : 2 * m ≤ 1 / 2 := gap_le_half hx' hgap''
        have P := ih (x - 2 * m) (2 * m) hx' (by linarith) hN' hy' hgap''
        rw [e4] at P
        exact providers_succ hm0 (by linarith) S2 S4 P
      · have hlim : ∀ w, IsFusible w → w < x → ∃ v, IsFusible v ∧ w < v ∧ v < x := by
          intro w hw hwx
          by_contra hcon
          apply hp
          refine ⟨w, hw, hwx, ?_⟩
          intro z hz hzmem
          exact hcon ⟨z, hz, hzmem.1, hzmem.2⟩
        exact providers_limit h2 hx hm0 hm hy hgap hlim S2 S4
    exact core hx hm0 hy hgap S1 S3 prov.1 prov.2 B

theorem main : H1 → H2 → H3 → type_of% @FusibleNumber.conj_7_1 := by
  intro h1 h2 h3 x y q n fus_x fus_y lt nmem m ℓ hq hmem
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr lt) (by norm_num : (1 / 2 : ℚ) < 1)
  have hN' : (1 : ℚ) / 2 ^ N ≤ y - x := by
    rw [one_div_pow] at hN
    exact hN.le
  have e : x + (y - x) = y := by ring
  have hy : IsFusible (x + (y - x)) := by rw [e]; exact fus_y
  have hgap : ∀ z, IsFusible z → z ∉ Set.Ioo x (x + (y - x)) := by rw [e]; exact nmem
  have h := all h1 h2 h3 N x (y - x) fus_x (sub_pos.mpr lt) hN' hy hgap n q hq
  rw [e] at h
  exact h hmem.1 hmem.2

end OMA.R_FusibleNumber_conj_7_1_R1
