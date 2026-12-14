import Std

/-! # §4.6. Potential, accounting, and a binary counter

The head is the least significant bit. The cost unit is a flip, the
body of the repeat loop. All bounds apply to every prefix of calls.
-/

namespace Algorithmics.Amortized

/-- Prefix cost for a trace indexed from zero. -/
def total (t : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total t n + t n

def charge (t φ : Nat → Int) (i : Nat) := t i + φ (i+1) - φ i

theorem telescope (t φ : Nat → Int) (n : Nat) :
    total (charge t φ) n = total t n + φ n - φ 0 := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total, charge, ih]; omega

theorem potential_bound (t φ : Nat → Int) (n : Nat) (h : φ 0 ≤ φ n) :
    total t n ≤ total (charge t φ) n := by
  rw [telescope]
  omega

/-- An allowance of c tokens per call is sufficient if no prefix overdraws. -/
theorem accounting (t balance : Nat → Int) (c : Int) (start : balance 0 = 0)
    (step : ∀ i, balance (i+1) = balance i + c - t i)
    (solvent : ∀ i, 0 ≤ balance i) (n : Nat) : total t n ≤ n * c := by
  have invariant : total t n + balance n = n * c := by
    induction n with
    | zero => simp [total, start]
    | succ i ih =>
      rw [total, step, Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
  have := solvent n
  omega

abbrev Bits := List Bool

def value : Bits → Nat
  | [] => 0
  | b::bs => 2 * value bs + b.toNat

def ones : Bits → Nat
  | [] => 0
  | b::bs => ones bs + b.toNat

def count : Bits → Bits
  | [] => []
  | false::bs => true::bs
  | true::bs => false::count bs

def flips : Bits → Nat
  | [] => 0
  | false::_ => 1
  | true::bs => flips bs + 1

/-- The final carry bit, obtained in the same pass as the increment. -/
def carry : Bits → Bool
  | [] => true
  | false::_ => false
  | true::bs => carry bs

theorem width (bs : Bits) : (count bs).length = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [count, ih]

theorem fits (bs : Bits) : value bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [value, Nat.pow_succ] <;> omega

/-- The exact arithmetic of one increment, including wraparound. -/
theorem step (bs : Bits) :
    value (count bs) + (if carry bs then 2 ^ bs.length else 0) = value bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> cases h : carry bs <;>
      simp [count, carry, value, h, Nat.pow_succ] at * <;> omega

theorem increment_mod (bs : Bits) :
    value (count bs) = (value bs + 1) % (2 ^ bs.length) := by
  have h := step bs
  have h' := fits (count bs)
  rw [width] at h'
  rw [← h]
  cases carry bs <;> simp [Nat.mod_eq_of_lt h']

theorem worst_case (bs : Bits) : flips bs ≤ bs.length := by
  induction bs with
  | nil => exact Nat.le_refl 0
  | cons b bs ih => cases b <;> simp [flips, ih]

theorem all_ones (m : Nat) : flips (List.replicate m true) = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, flips, ih]

/-- The charge is two except at overflow, when it is zero. -/
theorem amortized_step (bs : Bits) :
    flips bs + ones (count bs) = ones bs + (if carry bs then 0 else 2) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [flips, count, ones, carry] <;> omega

def work (next : α → α) (cost : α → Nat) : Nat → α → Nat
  | 0, _ => 0
  | n+1, x => cost x + work next cost n (next x)

theorem work_bound (next : α → α) (cost φ : α → Nat)
    (c : Nat) (h : ∀ x, cost x + φ (next x) ≤ φ x + c) (n : Nat) (x : α) :
    work next cost n x ≤ φ x + n * c := by
  induction n generalizing x with
  | zero => simp [work]
  | succ n ih =>
    rw [work, Nat.succ_mul]
    have := ih (next x)
    have := h x
    omega

theorem initial (m : Nat) : ones (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ones, ih]

theorem linear_total (m n : Nat) :
    work count flips n (List.replicate m false) ≤ 2 * n := by
  have h (x : Bits) : flips x + ones (count x) ≤ ones x + 2 := by
    rw [amortized_step]
    split <;> omega
  simpa [initial, Nat.mul_comm] using work_bound count flips ones 2 h n (List.replicate m false)

example : value [true,true,false,true,true,false] = 27 ∧
    value (count [true,true,false,true,true,false]) = 28 ∧
    flips [true,true,false,true,true,false] = 3 := by decide

/-! ## Problem 4.19. Saturation
One extra flag freezes the counter on the first carry out. Its logical
value is then all ones, so we need neither a full scan on every call nor
a restoration pass. We charge one guard test per call plus the flips.
-/

structure Sat where
  bits : Bits
  frozen : Bool

def Sat.read (s : Sat) :=
  if s.frozen then 2 ^ s.bits.length - 1 else value s.bits

def Sat.next (s : Sat) : Sat :=
  if s.frozen then s else ⟨count s.bits, carry s.bits⟩

def Sat.cost (s : Sat) := if s.frozen then 1 else 1 + flips s.bits

def Sat.potential (s : Sat) := ones s.bits

theorem saturating_increment (s : Sat) :
    s.next.read = min (s.read + 1) (2 ^ s.bits.length - 1) := by
  rcases s with ⟨bs, f⟩
  have h := step bs
  have h' := fits (count bs)
  rw [width] at h'
  cases f <;> cases hc : carry bs <;>
    simp [Sat.next, Sat.read, hc, width] at * <;> omega

theorem saturating_linear (m n : Nat) :
    work Sat.next Sat.cost n ⟨List.replicate m false, false⟩ ≤ 3 * n := by
  have h (s : Sat) : s.cost + s.next.potential ≤ s.potential + 3 := by
    rcases s with ⟨bs, f⟩
    have am := amortized_step bs
    split at am <;> cases f <;> simp [Sat.next, Sat.potential, Sat.cost] <;> omega
  simpa [Sat.potential, initial, Nat.mul_comm] using
    work_bound Sat.next Sat.cost Sat.potential 3 h n ⟨List.replicate m false, false⟩

end Algorithmics.Amortized
