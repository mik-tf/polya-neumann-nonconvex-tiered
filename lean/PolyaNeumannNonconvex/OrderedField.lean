/-!
# PolyaNeumannNonconvex.OrderedField

Standalone ordered-field abstraction (zero external library dependencies) with
algebraic lemmas, natural-number powers, absolute value, `maxF`, and a
constructive exact-rational model `ExactRat.Q` providing concrete consistency
witnesses for all algebraic and assembly theorems.
-/

namespace PolyaNeumannNonconvex

class OrderedField (R : Type) extends Zero R, One R, Add R, Neg R, Mul R, LE R, LT R where
  inv : R → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_left_neg : ∀ a : R, (-a) + a = 0
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * inv a = 1
  zero_ne_one : (0 : R) ≠ 1
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ {a b c : R}, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ {a b : R}, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_le : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ (b ≤ a)
  add_le_add_left : ∀ a b c : R, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ {a b : R}, (0 : R) ≤ a → (0 : R) ≤ b → (0 : R) ≤ a * b

section OrderedFieldLemmas

variable {R : Type} [OrderedField R]

instance : Sub R := ⟨fun a b => a + (-b)⟩
instance : Div R := ⟨fun a b => a * OrderedField.inv b⟩
instance : Std.Associative (α := R) (· + ·) := ⟨OrderedField.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨OrderedField.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨OrderedField.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨OrderedField.mul_comm⟩

def ofNatF : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 1 => ofNatF n + 1

def powF (a : R) : Nat → R
  | 0 => 1
  | n + 1 => powF a n * a

noncomputable def maxF (a b : R) : R := by
  classical
  exact if a ≤ b then b else a

theorem add_zero (a : R) : a + 0 = a := by
  rw [OrderedField.add_comm, OrderedField.zero_add]

theorem add_right_neg (a : R) : a + (-a) = 0 := by
  rw [OrderedField.add_comm, OrderedField.add_left_neg]

theorem add_left_comm (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← OrderedField.add_assoc, OrderedField.add_comm a b, OrderedField.add_assoc]

theorem add_right_comm (a b c : R) : (a + b) + c = (a + c) + b := by
  rw [OrderedField.add_assoc, OrderedField.add_comm b c, ← OrderedField.add_assoc]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← OrderedField.mul_assoc, OrderedField.mul_comm a b, OrderedField.mul_assoc]

theorem mul_right_comm (a b c : R) : (a * b) * c = (a * c) * b := by
  rw [OrderedField.mul_assoc, OrderedField.mul_comm b c, ← OrderedField.mul_assoc]

theorem mul_one (a : R) : a * 1 = a := by
  rw [OrderedField.mul_comm, OrderedField.one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [OrderedField.mul_comm, OrderedField.left_distrib, OrderedField.mul_comm c a, OrderedField.mul_comm c b]

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl

theorem div_eq_mul_inv (a b : R) : a / b = a * OrderedField.inv b := rfl

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by
    rw [← OrderedField.left_distrib, add_zero]
  have h2 := congrArg (fun x => x + (-(a * 0))) h
  rw [OrderedField.add_assoc, add_right_neg, add_zero] at h2
  exact h2

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [OrderedField.mul_comm, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_right_neg, zero_mul]
  have h2 := congrArg (fun x => -(a * b) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [OrderedField.mul_comm, neg_mul, OrderedField.mul_comm]

theorem neg_neg (a : R) : -(-a) = a := by
  have h : (-a) + (-(-a)) = 0 := add_right_neg (-a)
  have h2 := congrArg (fun x => a + x) h
  rw [← OrderedField.add_assoc, add_right_neg, OrderedField.zero_add, add_zero] at h2
  exact h2

theorem neg_zero : -(0 : R) = 0 := by
  have h : (0 : R) + -(0 : R) = 0 := add_right_neg 0
  rw [OrderedField.zero_add] at h
  exact h

theorem neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  have h : (a + b) + ((-a) + (-b)) = 0 := by
    rw [OrderedField.add_assoc, ← OrderedField.add_assoc b (-a), OrderedField.add_comm b (-a),
        OrderedField.add_assoc (-a) b (-b), add_right_neg, add_zero, add_right_neg]
  have h2 := congrArg (fun x => -(a + b) + x) h
  rw [← OrderedField.add_assoc, OrderedField.add_left_neg, OrderedField.zero_add, add_zero] at h2
  exact h2.symm

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [sub_eq_add_neg, neg_add, neg_neg, OrderedField.add_comm, ← sub_eq_add_neg]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : a - a = 0 := add_right_neg a

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, add_right_neg, add_zero]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero]

theorem left_distrib_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg, ← sub_eq_add_neg]

theorem right_distrib_sub (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem inv_mul_cancel (a : R) (ha : a ≠ 0) : OrderedField.inv a * a = 1 := by
  rw [OrderedField.mul_comm, OrderedField.mul_inv_cancel a ha]

theorem div_self (a : R) (ha : a ≠ 0) : a / a = 1 :=
  OrderedField.mul_inv_cancel a ha

theorem div_mul_cancel (a b : R) (hb : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_inv, OrderedField.mul_assoc, inv_mul_cancel b hb, mul_one]

theorem mul_div_cancel (a b : R) (hb : b ≠ 0) : (a * b) / b = a := by
  rw [div_eq_mul_inv, OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one]

theorem mul_div_assoc (a b c : R) : (a * b) / c = a * (b / c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, OrderedField.mul_assoc]

theorem add_div (a b c : R) : (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib]

theorem sub_div (a b c : R) : (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, right_distrib_sub]

theorem neg_div (a b : R) : (-a) / b = -(a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]

theorem zero_div (a : R) : (0 : R) / a = 0 := zero_mul _

theorem inv_mul (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
    OrderedField.inv (a * b) = OrderedField.inv a * OrderedField.inv b := by
  have hab : a * b ≠ 0 := by
    intro h
    have h1 := congrArg (fun x => OrderedField.inv a * x) h
    rw [← OrderedField.mul_assoc, inv_mul_cancel a ha, OrderedField.one_mul, mul_zero] at h1
    exact hb h1
  have hprod : (a * b) * (OrderedField.inv a * OrderedField.inv b) = 1 := by
    calc (a * b) * (OrderedField.inv a * OrderedField.inv b)
      _ = (a * OrderedField.inv a) * (b * OrderedField.inv b) := by
          rw [OrderedField.mul_assoc, mul_left_comm b (OrderedField.inv a), ← OrderedField.mul_assoc]
      _ = 1 * 1 := by rw [OrderedField.mul_inv_cancel a ha, OrderedField.mul_inv_cancel b hb]
      _ = 1 := mul_one 1
  have h2 := congrArg (fun x => OrderedField.inv (a * b) * x) hprod
  rw [← OrderedField.mul_assoc, inv_mul_cancel (a * b) hab, OrderedField.one_mul, mul_one] at h2
  exact h2.symm

theorem div_div (a b c : R) (hb : b ≠ 0) (hc : c ≠ 0) : (a / b) / c = a / (b * c) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, OrderedField.mul_assoc, inv_mul b c hb hc]

theorem div_mul_div (a b c d : R) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, inv_mul b d hb hd]
  rw [OrderedField.mul_assoc, mul_left_comm (OrderedField.inv b) c, ← OrderedField.mul_assoc]

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) :=
  ((OrderedField.lt_iff_le_not_le a b).mp h).2

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h2 ⊢
  refine ⟨OrderedField.le_trans h1 h2.1, fun hca => h2.2 (OrderedField.le_trans hca h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [OrderedField.lt_iff_le_not_le] at h1 ⊢
  refine ⟨OrderedField.le_trans h1.1 h2, fun hca => h1.2 (OrderedField.le_trans h2 hca)⟩

theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact OrderedField.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  OrderedField.le_trans (add_le_add_right h1 c) (OrderedField.add_le_add_left c d b h2)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [OrderedField.lt_iff_le_not_le] at h ⊢
  refine ⟨OrderedField.add_le_add_left a b c h.1, fun hle => h.2 ?_⟩
  have h2 := OrderedField.add_le_add_left (c + b) (c + a) (-c) hle
  rw [← OrderedField.add_assoc, ← OrderedField.add_assoc, OrderedField.add_left_neg,
      OrderedField.zero_add, OrderedField.zero_add] at h2
  exact h2

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [OrderedField.add_comm a c, OrderedField.add_comm b c]
  exact add_lt_add_left h c

theorem add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h1 : (0 : R) + 0 < a + 0 := add_lt_add_right ha 0
  rw [add_zero, add_zero] at h1
  have h2 : a + 0 < a + b := add_lt_add_left hb a
  rw [add_zero] at h2
  exact lt_trans h1 h2

theorem add_pos_of_pos_of_nonneg {a b : R} (ha : (0 : R) < a) (hb : (0 : R) ≤ b) : (0 : R) < a + b := by
  have h2 : a + 0 ≤ a + b := OrderedField.add_le_add_left 0 b a hb
  rw [add_zero] at h2
  exact lt_of_lt_of_le ha h2

theorem add_pos_of_nonneg_of_pos {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  rw [OrderedField.add_comm]
  exact add_pos_of_pos_of_nonneg hb ha

theorem add_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : (0 : R) ≤ b - a := by
  have h2 := add_le_add_right h (-a)
  rw [add_right_neg] at h2
  exact h2

theorem sub_pos_of_lt {a b : R} (h : a < b) : (0 : R) < b - a := by
  have h2 := add_lt_add_right h (-a)
  rw [add_right_neg] at h2
  exact h2

theorem le_of_sub_nonneg {a b : R} (h : (0 : R) ≤ b - a) : a ≤ b := by
  have h2 := add_le_add_right h a
  rw [OrderedField.zero_add, sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero] at h2
  exact h2

theorem lt_of_sub_pos {a b : R} (h : (0 : R) < b - a) : a < b := by
  have h2 := add_lt_add_right h a
  rw [OrderedField.zero_add, sub_eq_add_neg, OrderedField.add_assoc, OrderedField.add_left_neg, add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : (0 : R) ≤ -a := by
  have h2 := add_le_add_right h (-a)
  rw [add_right_neg, OrderedField.zero_add] at h2
  exact h2

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := sub_nonneg_of_le h
  have h2 : (-a) - (-b) = b - a := by
    rw [sub_eq_add_neg, neg_neg, OrderedField.add_comm, ← sub_eq_add_neg]
  exact le_of_sub_nonneg (h2 ▸ h1)

theorem sub_le_sub {a b c d : R} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  add_le_add h1 (neg_le_neg h2)

theorem sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  rcases OrderedField.le_total 0 a with ha | ha
  · exact OrderedField.mul_nonneg ha ha
  · have hna : (0 : R) ≤ -a := neg_nonneg_of_nonpos ha
    have h := OrderedField.mul_nonneg hna hna
    rw [neg_mul_neg] at h
    exact h

theorem zero_lt_one : (0 : R) < 1 := by
  have h : (0 : R) ≤ 1 := by
    have hsq := sq_nonneg (1 : R)
    rw [mul_one] at hsq
    exact hsq
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨h, fun h10 => OrderedField.zero_ne_one (OrderedField.le_antisymm h h10)⟩

theorem ne_zero_of_pos {a : R} (ha : (0 : R) < a) : a ≠ 0 := by
  intro heq
  rw [heq] at ha
  exact (not_le_of_lt ha) (OrderedField.le_refl 0)

theorem mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  have hle : (0 : R) ≤ a * b := OrderedField.mul_nonneg (le_of_lt ha) (le_of_lt hb)
  rw [OrderedField.lt_iff_le_not_le]
  refine ⟨hle, fun hba => ?_⟩
  have heq : a * b = 0 := OrderedField.le_antisymm hba hle
  have hinv := congrArg (fun x => OrderedField.inv a * x) heq
  rw [← OrderedField.mul_assoc, inv_mul_cancel a (ne_zero_of_pos ha), OrderedField.one_mul, mul_zero] at hinv
  exact ne_zero_of_pos hb hinv

theorem inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < OrderedField.inv a := by
  rcases OrderedField.le_total (OrderedField.inv a) 0 with hle | hge
  · have hna : (0 : R) ≤ -(OrderedField.inv a) := neg_nonneg_of_nonpos hle
    have hm := OrderedField.mul_nonneg (le_of_lt ha) hna
    rw [mul_neg, OrderedField.mul_inv_cancel a (ne_zero_of_pos ha)] at hm
    have h1 := add_le_add_right hm 1
    rw [OrderedField.zero_add, OrderedField.add_left_neg] at h1
    exact absurd h1 (not_le_of_lt zero_lt_one)
  · rw [OrderedField.lt_iff_le_not_le]
    refine ⟨hge, fun hle => ?_⟩
    have h0 : OrderedField.inv a = 0 := OrderedField.le_antisymm hle hge
    have h1 := OrderedField.mul_inv_cancel a (ne_zero_of_pos ha)
    rw [h0, mul_zero] at h1
    exact OrderedField.zero_ne_one h1

theorem div_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) ≤ a / b :=
  OrderedField.mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a / b :=
  mul_pos ha (inv_pos hb)

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  have hsub := sub_nonneg_of_le h
  have hm := OrderedField.mul_nonneg hc hsub
  rw [sub_eq_add_neg, OrderedField.left_distrib, mul_neg] at hm
  exact le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : (0 : R) < c) : c * a < c * b := by
  have hsub := sub_pos_of_lt h
  have hm := mul_pos hc hsub
  rw [left_distrib_sub] at hm
  exact lt_of_sub_pos hm

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : (0 : R) < c) : a * c < b * c := by
  rw [OrderedField.mul_comm a c, OrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem div_le_div_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) < c) : a / c ≤ b / c :=
  mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))

theorem le_div_iff {a b c : R} (hc : (0 : R) < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel b c (ne_zero_of_pos hc)] at hm
    exact hm
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel c (ne_zero_of_pos hc), mul_one] at hm
    exact hm

theorem div_le_iff {a b c : R} (hc : (0 : R) < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel a c (ne_zero_of_pos hc)] at hm
    exact hm
  · intro h
    have hm := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel c (ne_zero_of_pos hc), mul_one] at hm
    exact hm

theorem div_lt_iff {a b c : R} (hc : (0 : R) < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have hm := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel a c (ne_zero_of_pos hc)] at hm
    exact hm
  · intro h
    have hm := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel c (ne_zero_of_pos hc), mul_one] at hm
    exact hm

theorem inv_le_inv_of_le {a b : R} (ha : (0 : R) < a) (hab : a ≤ b) :
    OrderedField.inv b ≤ OrderedField.inv a := by
  have hb : (0 : R) < b := lt_of_lt_of_le ha hab
  have h1 : (1 : R) * OrderedField.inv b ≤ (b / a) * OrderedField.inv b := by
    apply mul_le_mul_of_nonneg_right _ (le_of_lt (inv_pos hb))
    rw [le_div_iff ha, OrderedField.one_mul]
    exact hab
  rw [OrderedField.one_mul, div_eq_mul_inv, OrderedField.mul_assoc,
      OrderedField.mul_comm (OrderedField.inv a) (OrderedField.inv b),
      ← OrderedField.mul_assoc, OrderedField.mul_inv_cancel b (ne_zero_of_pos hb),
      OrderedField.one_mul] at h1
  exact h1

theorem le_of_sq_le_sq {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  rcases OrderedField.le_total a b with hle | hge
  · exact hle
  · have hsub := sub_nonneg_of_le hge
    have hdiff : (0 : R) ≤ (b - a) * (b + a) := by
      have heq : (b - a) * (b + a) = b * b - a * a := by
        rw [right_distrib_sub, OrderedField.left_distrib, OrderedField.left_distrib,
            OrderedField.mul_comm a b, sub_eq_add_neg, neg_add,
            OrderedField.add_assoc, ← OrderedField.add_assoc (b * a), add_right_neg,
            OrderedField.zero_add, ← sub_eq_add_neg]
      rw [heq]
      exact sub_nonneg_of_le h
    rcases OrderedField.le_total (b + a) 0 with hba0 | hbap
    · have ha0 : a = 0 := OrderedField.le_antisymm
        (OrderedField.le_trans (OrderedField.add_le_add_left 0 b a hb |> fun x => by rwa [add_zero, OrderedField.add_comm] at x) hba0) ha
      have hb0 : b = 0 := OrderedField.le_antisymm
        (OrderedField.le_trans (add_le_add_right ha b |> fun x => by rwa [OrderedField.zero_add, OrderedField.add_comm] at x) hba0) hb
      rw [ha0, hb0]; exact OrderedField.le_refl 0
    · by_cases hzero : b + a = 0
      · have hle0 : b + a ≤ 0 := hzero ▸ OrderedField.le_refl (0 : R)
        have ha0 : a = 0 := OrderedField.le_antisymm
          (OrderedField.le_trans (OrderedField.add_le_add_left 0 b a hb |> fun x => by rwa [add_zero, OrderedField.add_comm] at x) hle0) ha
        have hb0 : b = 0 := OrderedField.le_antisymm
          (OrderedField.le_trans (add_le_add_right ha b |> fun x => by rwa [OrderedField.zero_add, OrderedField.add_comm] at x) hle0) hb
        rw [ha0, hb0]; exact OrderedField.le_refl 0
      · have hpos : (0 : R) < b + a := by
          rw [OrderedField.lt_iff_le_not_le]
          exact ⟨hbap, fun hle0 => hzero (OrderedField.le_antisymm hle0 hbap)⟩
        have hba : (0 : R) ≤ b - a := by
          have hm := mul_le_mul_of_nonneg_right hdiff (le_of_lt (inv_pos hpos))
          rw [zero_mul, OrderedField.mul_assoc,
              OrderedField.mul_inv_cancel (b + a) (ne_zero_of_pos hpos), mul_one] at hm
          exact hm
        exact le_of_sub_nonneg hba

theorem powF_zero (a : R) : powF a 0 = 1 := rfl
theorem powF_succ (a : R) (n : Nat) : powF a (n + 1) = powF a n * a := rfl
theorem powF_one (a : R) : powF a 1 = a := OrderedField.one_mul a

theorem powF_add (a : R) (m n : Nat) : powF a (m + n) = powF a m * powF a n := by
  induction n with
  | zero => rw [Nat.add_zero, powF_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, powF_succ, ih, powF_succ, OrderedField.mul_assoc]

theorem powF_mul_distrib (a b : R) (n : Nat) : powF (a * b) n = powF a n * powF b n := by
  induction n with
  | zero => rw [powF_zero, powF_zero, powF_zero, mul_one]
  | succ k ih =>
    rw [powF_succ, powF_succ, powF_succ, ih]
    rw [OrderedField.mul_assoc, mul_left_comm (powF b k) a, ← OrderedField.mul_assoc]

theorem powF_div_distrib (a b : R) (hb : b ≠ 0) (n : Nat) : powF (a / b) n = powF a n / powF b n := by
  induction n with
  | zero => rw [powF_zero, powF_zero, powF_zero, div_self 1 (ne_zero_of_pos zero_lt_one)]
  | succ k ih =>
    have hbk : powF b k ≠ 0 := by
      clear ih
      induction k with
      | zero => exact ne_zero_of_pos zero_lt_one
      | succ j ihj =>
        intro h
        rw [powF_succ] at h
        have h1 := congrArg (fun x => x * OrderedField.inv b) h
        rw [OrderedField.mul_assoc, OrderedField.mul_inv_cancel b hb, mul_one, zero_mul] at h1
        exact ihj h1
    rw [powF_succ, powF_succ, powF_succ, ih, div_mul_div _ _ _ _ hbk hb]

theorem powF_nonneg {a : R} (ha : (0 : R) ≤ a) (n : Nat) : (0 : R) ≤ powF a n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact OrderedField.mul_nonneg ih ha

theorem powF_pos {a : R} (ha : (0 : R) < a) (n : Nat) : (0 : R) < powF a n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos ih ha

theorem powF_le_powF {a b : R} (ha : (0 : R) ≤ a) (h : a ≤ b) (n : Nat) :
    powF a n ≤ powF b n := by
  have hb : (0 : R) ≤ b := OrderedField.le_trans ha h
  induction n with
  | zero => exact OrderedField.le_refl 1
  | succ k ih =>
    rw [powF_succ, powF_succ]
    exact OrderedField.le_trans
      (mul_le_mul_of_nonneg_right ih ha)
      (mul_le_mul_of_nonneg_left h (powF_nonneg hb k))

theorem le_of_powF_le_powF {a b : R} (_ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b)
    {n : Nat} (hn : 0 < n) (h : powF a n ≤ powF b n) : a ≤ b := by
  rcases OrderedField.le_total a b with hle | hge
  · exact hle
  · have hlt_imp : ∀ x y : R, (0 : R) ≤ y → y < x → powF y n < powF x n := by
      intro x y hy hyx
      have hx : (0 : R) < x := lt_of_le_of_lt hy hyx
      cases n with
      | zero => cases hn
      | succ m =>
        clear hn h hge _ha hb a b
        induction m with
        | zero => rw [powF_one, powF_one]; exact hyx
        | succ k ih =>
          rw [powF_succ, powF_succ]
          have h1 : powF y (k + 1) * y ≤ powF x (k + 1) * y :=
            mul_le_mul_of_nonneg_right (le_of_lt ih) hy
          have h2 : powF x (k + 1) * y < powF x (k + 1) * x :=
            mul_lt_mul_of_pos_left hyx (powF_pos hx (k + 1))
          exact lt_of_le_of_lt h1 h2
    by_cases heq : b = a
    · rw [heq]; exact OrderedField.le_refl a
    · have hba : b < a := by
        rw [OrderedField.lt_iff_le_not_le]
        exact ⟨hge, fun hab => heq (OrderedField.le_antisymm hge hab)⟩
      exact absurd h (not_le_of_lt (hlt_imp a b hb hba))

theorem le_maxF_left (a b : R) : a ≤ maxF a b := by
  unfold maxF
  split
  · assumption
  · exact OrderedField.le_refl a

theorem le_maxF_right (a b : R) : b ≤ maxF a b := by
  unfold maxF
  split
  · exact OrderedField.le_refl b
  · rename_i h
    rcases OrderedField.le_total a b with hab | hba
    · exact absurd hab h
    · exact hba

theorem ofNatF_zero : ofNatF (R := R) 0 = 0 := rfl
theorem ofNatF_one : ofNatF (R := R) 1 = 1 := rfl

theorem ofNatF_succ (n : Nat) : ofNatF (R := R) (n + 1) = ofNatF n + 1 := by
  cases n with
  | zero => change (1 : R) = 0 + 1; rw [OrderedField.zero_add]
  | succ k => rfl

theorem ofNatF_add (m n : Nat) : ofNatF (R := R) (m + n) = ofNatF m + ofNatF n := by
  induction n with
  | zero => rw [Nat.add_zero, ofNatF_zero, add_zero]
  | succ k ih =>
    rw [Nat.add_succ, ofNatF_succ, ih, ofNatF_succ, OrderedField.add_assoc]

theorem ofNatF_mul (m n : Nat) : ofNatF (R := R) (m * n) = ofNatF m * ofNatF n := by
  induction n with
  | zero => rw [Nat.mul_zero, ofNatF_zero, mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ, ofNatF_add, ih, ofNatF_succ, OrderedField.left_distrib, mul_one]

theorem ofNatF_pow (m n : Nat) : ofNatF (R := R) (m ^ n) = powF (ofNatF m) n := by
  induction n with
  | zero => rw [Nat.pow_zero, powF_zero, ofNatF_one]
  | succ k ih => rw [Nat.pow_succ, ofNatF_mul, ih, powF_succ]

theorem ofNatF_nonneg (n : Nat) : (0 : R) ≤ ofNatF n := by
  induction n with
  | zero => exact OrderedField.le_refl 0
  | succ k ih =>
    rw [ofNatF_succ]
    exact add_nonneg ih (le_of_lt zero_lt_one)

theorem ofNatF_pos {n : Nat} (hn : 0 < n) : (0 : R) < ofNatF n := by
  cases n with
  | zero => cases hn
  | succ k =>
    rw [ofNatF_succ]
    exact add_pos_of_nonneg_of_pos (ofNatF_nonneg k) zero_lt_one

theorem ofNatF_le_ofNatF {m n : Nat} (h : m ≤ n) : ofNatF (R := R) m ≤ ofNatF n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [ofNatF_add]
  have h0 := OrderedField.add_le_add_left (0 : R) (ofNatF k) (ofNatF m) (ofNatF_nonneg k)
  rwa [add_zero] at h0

theorem ofNatF_ne_zero {n : Nat} (hn : 0 < n) : ofNatF (R := R) n ≠ 0 :=
  ne_zero_of_pos (ofNatF_pos hn)

/-- Rational fraction equality in any `OrderedField R`. -/
theorem ofNatF_div_eq {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d = c * b) :
    (ofNatF a : R) / ofNatF b = ofNatF c / ofNatF d := by
  have hbne : ofNatF (R := R) b ≠ 0 := ofNatF_ne_zero hb
  have hdne : ofNatF (R := R) d ≠ 0 := ofNatF_ne_zero hd
  have h1 : (ofNatF a : R) * ofNatF d = ofNatF c * ofNatF b := by
    rw [← ofNatF_mul, ← ofNatF_mul, h]
  have h2 := congrArg (fun x => x / (ofNatF (R := R) b * ofNatF d)) h1
  have hl : ((ofNatF a : R) * ofNatF d) / (ofNatF b * ofNatF d) = ofNatF a / ofNatF b := by
    rw [← div_mul_div (ofNatF a) (ofNatF b) (ofNatF d) (ofNatF d) hbne hdne,
        div_self (ofNatF d) hdne, mul_one]
  have hr : ((ofNatF c : R) * ofNatF b) / (ofNatF b * ofNatF d) = ofNatF c / ofNatF d := by
    rw [OrderedField.mul_comm (ofNatF c) (ofNatF b),
        ← div_mul_div (ofNatF b) (ofNatF b) (ofNatF c) (ofNatF d) hbne hdne,
        div_self (ofNatF b) hbne, OrderedField.one_mul]
  rw [hl, hr] at h2
  exact h2

/-- Rational fraction addition in any `OrderedField R`. -/
theorem ofNatF_div_add {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    (ofNatF a : R) / ofNatF b + ofNatF c / ofNatF d
      = ofNatF (a * d + c * b) / ofNatF (b * d) := by
  have h1 : (ofNatF a : R) / ofNatF b = ofNatF (a * d) / ofNatF (b * d) :=
    ofNatF_div_eq hb (Nat.mul_pos hb hd) (by
      rw [Nat.mul_comm b d, ← Nat.mul_assoc])
  have h2 : (ofNatF c : R) / ofNatF d = ofNatF (c * b) / ofNatF (b * d) :=
    ofNatF_div_eq hd (Nat.mul_pos hb hd) (by
      rw [Nat.mul_assoc])
  rw [h1, h2, ← add_div, ← ofNatF_add]

/-- Rational fraction multiplication in any `OrderedField R`. -/
theorem ofNatF_div_mul {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    ((ofNatF a : R) / ofNatF b) * (ofNatF c / ofNatF d)
      = ofNatF (a * c) / ofNatF (b * d) := by
  have hbne : ofNatF (R := R) b ≠ 0 := ofNatF_ne_zero hb
  have hdne : ofNatF (R := R) d ≠ 0 := ofNatF_ne_zero hd
  rw [div_mul_div (ofNatF a) (ofNatF b) (ofNatF c) (ofNatF d) hbne hdne,
      ← ofNatF_mul, ← ofNatF_mul]

/-- Strict inequality of positive fractions via cross-multiplication. -/
theorem ofNatF_div_lt {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d < c * b) :
    (ofNatF a : R) / ofNatF b < ofNatF c / ofNatF d := by
  have hbpos : (0 : R) < ofNatF b := ofNatF_pos hb
  have hdpos : (0 : R) < ofNatF d := ofNatF_pos hd
  have hbdpos : (0 : R) < ofNatF b * ofNatF d := mul_pos hbpos hdpos
  have hlt_nat : (ofNatF (a * d) : R) < ofNatF (c * b) := by
    have hsucc : a * d + 1 ≤ c * b := h
    have hle : (ofNatF (a * d + 1) : R) ≤ ofNatF (c * b) := ofNatF_le_ofNatF hsucc
    rw [ofNatF_succ] at hle
    have hlt1 : (ofNatF (a * d) : R) < ofNatF (a * d) + 1 := by
      have h0 := add_lt_add_left (R := R) zero_lt_one (ofNatF (a * d))
      rwa [add_zero] at h0
    exact lt_of_lt_of_le hlt1 hle
  rw [ofNatF_mul, ofNatF_mul] at hlt_nat
  have hdiv := mul_lt_mul_of_pos_right hlt_nat (inv_pos hbdpos)
  change ((ofNatF a : R) * ofNatF d) / (ofNatF b * ofNatF d)
    < ((ofNatF c : R) * ofNatF b) / (ofNatF b * ofNatF d) at hdiv
  have hbne : ofNatF (R := R) b ≠ 0 := ne_zero_of_pos hbpos
  have hdne : ofNatF (R := R) d ≠ 0 := ne_zero_of_pos hdpos
  rw [← div_mul_div (ofNatF a) (ofNatF b) (ofNatF d) (ofNatF d) hbne hdne,
      div_self (ofNatF d) hdne, mul_one] at hdiv
  rw [OrderedField.mul_comm (ofNatF c) (ofNatF b),
      ← div_mul_div (ofNatF b) (ofNatF b) (ofNatF c) (ofNatF d) hbne hdne,
      div_self (ofNatF b) hbne, OrderedField.one_mul] at hdiv
  exact hdiv

/-- Non-strict inequality of fractions via cross-multiplication. -/
theorem ofNatF_div_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    (ofNatF a : R) / ofNatF b ≤ ofNatF c / ofNatF d := by
  rcases Nat.eq_or_lt_of_le h with heq | hlt
  · rw [ofNatF_div_eq hb hd heq]
    exact OrderedField.le_refl _
  · exact le_of_lt (ofNatF_div_lt hb hd hlt)

/-- If `x * x <= b * b` and `0 <= b`, then `-b <= x` and `x <= b`. -/
theorem bounds_of_sq_le_sq {x b : R} (hb : (0 : R) ≤ b) (h : x * x ≤ b * b) :
    -b ≤ x ∧ x ≤ b := by
  constructor
  · rcases OrderedField.le_total 0 x with hx | hx
    · exact OrderedField.le_trans (by
        have h0 := neg_le_neg hb; rwa [neg_zero] at h0) hx
    · have hnx : (0 : R) ≤ -x := neg_nonneg_of_nonpos hx
      have hsq : (-x) * (-x) ≤ b * b := by rwa [neg_mul_neg]
      have hle : -x ≤ b := le_of_sq_le_sq hnx hb hsq
      have hneg := neg_le_neg hle
      rwa [neg_neg] at hneg
  · rcases OrderedField.le_total 0 x with hx | hx
    · exact le_of_sq_le_sq hx hb h
    · exact OrderedField.le_trans hx hb

end OrderedFieldLemmas

/-! ### Constructive exact rational model `ExactRat.Q` -/

structure ExactRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace ExactRat

def eqv (a b : ExactRat) : Prop := a.num * b.den = b.num * a.den

instance (a b : ExactRat) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

theorem eqv_refl (a : ExactRat) : eqv a a := rfl
theorem eqv_symm {a b : ExactRat} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : ExactRat} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  unfold eqv at h1 h2 ⊢
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have h : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
      _ = (a.num * b.den) * c.den := by rw [Int.mul_right_comm]
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by rw [Int.mul_right_comm]
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = c.num * a.den * b.den := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb h

instance instSetoid : Setoid ExactRat where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def Q := Quotient instSetoid

def mkQ (n d : Int) (hd : 0 < d) : Q := Quotient.mk instSetoid ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mkQ n 1 (by decide)

def addRaw (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : ExactRat) : ExactRat :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : ExactRat) : ExactRat :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : ExactRat) : ExactRat :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, Int.neg_pos_of_neg h2⟩
  else ⟨0, 1, by decide⟩

def leRaw (a b : ExactRat) : Prop := a.num * b.den ≤ b.num * a.den

theorem add_wd (a₁ b₁ a₂ b₂ : ExactRat) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold eqv at ha hb ⊢
  unfold addRaw; dsimp
  calc (a₁.num * b₁.den + b₁.num * a₁.den) * (a₂.den * b₂.den)
    _ = (a₁.num * a₂.den) * (b₁.den * b₂.den) + (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
        rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) + (b₂.num * b₁.den) * (a₁.den * a₂.den) := by
        rw [ha, hb]
    _ = (a₂.num * b₂.den + b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]

theorem neg_wd (a b : ExactRat) (h : eqv a b) : eqv (negRaw a) (negRaw b) := by
  unfold eqv at h ⊢; unfold negRaw; dsimp
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mul_wd (a₁ b₁ a₂ b₂ : ExactRat) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    eqv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold eqv at ha hb ⊢; unfold mulRaw; dsimp
  calc (a₁.num * b₁.num) * (a₂.den * b₂.den)
    _ = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha, hb]
    _ = (a₂.num * b₂.num) * (a₁.den * b₁.den) := by simp [Int.mul_comm, Int.mul_left_comm]

theorem inv_wd (a b : ExactRat) (h : eqv a b) : eqv (invRaw a) (invRaw b) := by
  unfold eqv at h ⊢; unfold invRaw
  have ha_pos := a.den_pos
  have hb_pos := b.den_pos
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := by
      have hm : 0 < a.num * b.den := Int.mul_pos ha1 hb_pos
      rw [h] at hm
      by_cases hbp : 0 < b.num
      · exact hbp
      · have hble : b.num ≤ 0 := by omega
        have hle0 : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hble (Int.le_of_lt ha_pos)
        omega
    simp only [ha1, hb1, dite_true]
    rw [Int.mul_comm, ← h, Int.mul_comm]
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (0 < b.num) := by
        intro hbp
        have hm : 0 < b.num * a.den := Int.mul_pos hbp ha_pos
        rw [← h] at hm
        have hle0 : a.num * b.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt ha2) (Int.le_of_lt hb_pos)
        omega
      have hb2 : b.num < 0 := by
        have hm : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb_pos
        rw [h] at hm
        by_cases hbn : b.num < 0
        · exact hbn
        · have hbge : 0 ≤ b.num := by omega
          have hge0 : 0 ≤ b.num * a.den := Int.mul_nonneg hbge (Int.le_of_lt ha_pos)
          omega
      simp only [ha1, ha2, hb1, hb2, dite_false, dite_true]
      simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      rw [Int.mul_comm, ← h, Int.mul_comm]
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        have hne : a.den ≠ 0 := Int.ne_of_gt ha_pos
        exact (Int.mul_eq_zero.mp h.symm).resolve_right hne
      simp [ha0, hb0]

theorem le_wd (a₁ b₁ a₂ b₂ : ExactRat) (ha : eqv a₁ a₂) (hb : eqv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  apply propext
  unfold eqv at ha hb; unfold leRaw
  constructor
  · intro h
    have h1 : a₁.num * b₁.den * (a₂.den * b₂.den) ≤ b₁.num * a₁.den * (a₂.den * b₂.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₂.den_pos b₂.den_pos))
    have e1 : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, ha, hb] at h1
    have e3 : a₂.num * a₁.den * (b₁.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e4 : b₂.num * b₁.den * (a₁.den * a₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e3, e4] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos a₁.den_pos b₁.den_pos)
  · intro h
    have h1 : a₂.num * b₂.den * (a₁.den * b₁.den) ≤ b₂.num * a₂.den * (a₁.den * b₁.den) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos a₁.den_pos b₁.den_pos))
    have e1 : a₂.num * b₂.den * (a₁.den * b₁.den) = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b₂.num * a₂.den * (a₁.den * b₁.den) = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, ← ha, ← hb] at h1
    have e3 : a₁.num * a₂.den * (b₂.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    have e4 : b₁.num * b₂.den * (a₂.den * a₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
      simp [Int.mul_comm, Int.mul_left_comm]
    rw [e3, e4] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos a₂.den_pos b₂.den_pos)

instance : Zero Q := ⟨ofInt 0⟩
instance : One Q := ⟨ofInt 1⟩
instance : Add Q := ⟨Quotient.lift₂ (fun a b => Quotient.mk instSetoid (addRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (add_wd _ _ _ _ ha hb))⟩
instance : Neg Q := ⟨Quotient.lift (fun a => Quotient.mk instSetoid (negRaw a)) (fun _ _ h => Quotient.sound (neg_wd _ _ h))⟩
instance : Mul Q := ⟨Quotient.lift₂ (fun a b => Quotient.mk instSetoid (mulRaw a b)) (fun _ _ _ _ ha hb => Quotient.sound (mul_wd _ _ _ _ ha hb))⟩
def invQ : Q → Q := Quotient.lift (fun a => Quotient.mk instSetoid (invRaw a)) (fun _ _ h => Quotient.sound (inv_wd _ _ h))
instance : LE Q := ⟨Quotient.lift₂ leRaw le_wd⟩
instance : LT Q := ⟨fun x y => x ≤ y ∧ ¬ (y ≤ x)⟩

instance : OrderedField Q where
  inv := invQ
  add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (addRaw (addRaw a b) c) (addRaw a (addRaw b c))
    unfold eqv addRaw; dsimp
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : a.num * b.den * c.den * (a.den * (b.den * c.den)) =
              a.num * (b.den * c.den) * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : b.num * a.den * c.den * (a.den * (b.den * c.den)) =
              b.num * c.den * a.den * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    have e3 : c.num * (a.den * b.den) * (a.den * (b.den * c.den)) =
              c.num * b.den * a.den * (a.den * b.den * c.den) := by simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2, e3, Int.add_assoc, ← Int.add_mul, Int.add_mul (b.num * c.den)]
  add_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change eqv (addRaw a b) (addRaw b a)
    unfold eqv addRaw; dsimp
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]
  zero_add := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (addRaw ⟨0, 1, _⟩ a) a
    unfold eqv addRaw; dsimp
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]
  add_left_neg := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (addRaw (negRaw a) a) ⟨0, 1, _⟩
    unfold eqv addRaw negRaw; dsimp
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (mulRaw (mulRaw a b) c) (mulRaw a (mulRaw b c))
    unfold eqv mulRaw; dsimp
    rw [Int.mul_assoc a.num, Int.mul_assoc a.den]
  mul_comm := fun x y => Quotient.inductionOn₂ x y fun a b => by
    apply Quotient.sound
    change eqv (mulRaw a b) (mulRaw b a)
    unfold eqv mulRaw; dsimp
    rw [Int.mul_comm a.num b.num, Int.mul_comm a.den b.den]
  one_mul := fun x => Quotient.inductionOn x fun a => by
    apply Quotient.sound
    change eqv (mulRaw ⟨1, 1, _⟩ a) a
    unfold eqv mulRaw; dsimp
    rw [Int.one_mul, Int.one_mul]
  left_distrib := fun x y z => Quotient.inductionOn₃ x y z fun a b c => by
    apply Quotient.sound
    change eqv (mulRaw a (addRaw b c)) (addRaw (mulRaw a b) (mulRaw a c))
    unfold eqv addRaw mulRaw; dsimp
    rw [Int.mul_add, Int.add_mul, Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
  mul_inv_cancel := fun x hx => Quotient.inductionOn x (fun a ha => by
    apply Quotient.sound
    change eqv (mulRaw a (invRaw a)) ⟨1, 1, _⟩
    unfold eqv mulRaw invRaw; dsimp
    have hne : a.num ≠ 0 := by
      intro h0; apply ha; apply Quotient.sound; change eqv a ⟨0, 1, _⟩; unfold eqv; dsimp; rw [h0]; simp
    by_cases h1 : 0 < a.num
    · simp [h1, Int.mul_comm]
    · have h2 : a.num < 0 := by omega
      simp [h1, h2, Int.mul_neg, Int.mul_comm]) hx
  zero_ne_one := by
    intro h
    have he : eqv ⟨0, 1, by decide⟩ ⟨1, 1, by decide⟩ := Quotient.exact h
    unfold eqv at he; dsimp at he; omega
  le_refl := fun x => Quotient.inductionOn x fun a => Int.le_refl _
  le_trans := fun {x y z} hxy hyz => Quotient.inductionOn₃ x y z (fun a b c h1 h2 => by
    change leRaw a b at h1; change leRaw b c at h2; change leRaw a c
    unfold leRaw at h1 h2 ⊢
    have h1' : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt c.den_pos)
    have h2' : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt a.den_pos)
    have mid : b.num * a.den * c.den = b.num * c.den * a.den := Int.mul_right_comm _ _ _
    have h3 : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
      rw [Int.mul_right_comm a.num c.den b.den, Int.mul_right_comm c.num a.den b.den]
      exact Int.le_trans h1' (mid ▸ h2')
    exact Int.le_of_mul_le_mul_right h3 b.den_pos) hxy hyz
  le_antisymm := fun {x y} hxy hyx => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    apply Quotient.sound; change eqv a b; unfold eqv
    change leRaw a b at h1; change leRaw b a at h2; unfold leRaw at h1 h2
    exact Int.le_antisymm h1 h2) hxy hyx
  le_total := fun x y => Quotient.inductionOn₂ x y fun a b => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun x y z h => Quotient.inductionOn₃ x y z (fun a b c h1 => by
    change leRaw a b at h1; change leRaw (addRaw c a) (addRaw c b)
    unfold leRaw at h1 ⊢; unfold addRaw; dsimp
    have h1' : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
      Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (Int.mul_pos c.den_pos c.den_pos))
    have e1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
              c.num * a.den * c.den * b.den + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    have e2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
              c.num * a.den * c.den * b.den + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> simp [Int.mul_comm, Int.mul_left_comm]
    rw [e1, e2]
    exact Int.add_le_add_left h1' _) h
  mul_nonneg := fun {x y} hx hy => Quotient.inductionOn₂ x y (fun a b h1 h2 => by
    change leRaw ⟨0, 1, _⟩ a at h1; change leRaw ⟨0, 1, _⟩ b at h2; change leRaw ⟨0, 1, _⟩ (mulRaw a b)
    unfold leRaw at h1 h2 ⊢; unfold mulRaw; dsimp at h1 h2 ⊢
    rw [Int.zero_mul, Int.mul_one] at h1 h2 ⊢
    exact Int.mul_nonneg h1 h2) hx hy

end ExactRat

end PolyaNeumannNonconvex
