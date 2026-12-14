import Chains

/-! Chapter 8, §8.8. A top-down implementation of the matrix-chain
recurrence. The functional cache has an explicit empty marker, so a valid
zero-cost entry can be reused. Theorems concern correctness and persistence
of entries, independent of the physical cost of the lookup representation. -/
namespace Algorithmics.Dynamic.Chain

abbrev Cache := Nat → Nat → Option Result
abbrev Query := Nat × Nat

def Valid (d : Nat → Nat) (c : Cache) :=
  ∀ i j r, c i j = some r → Best d i j r

def Extends (c c' : Cache) := ∀ i j r, c i j = some r → c' i j = some r
def Known (c : Cache) (i j : Nat) := ∃ r, c i j = some r
def read (c : Cache) : Table := fun i j => (c i j).getD (0,.leaf i)
def put (c : Cache) (i j : Nat) (r : Result) : Cache :=
  fun a b => if i = a ∧ j = b then some r else c a b

def Success (d : Nat → Nat) (c c' : Cache) (i j : Nat) :=
  Valid d c' ∧ Extends c c' ∧ Known c' i j

theorem put_success {d : Nat → Nat} {c : Cache} {i j : Nat} {r : Result}
    (hv : Valid d c) (h : c i j = none) (hb : Best d i j r) :
    Success d c (put c i j r) i j := by
  refine ⟨?_, ?_, ⟨r,by simp [put]⟩⟩
  · intro a b p hp
    unfold put at hp
    split at hp
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      cases hp
      exact hb
    · exact hv _ _ _ hp
  · intro a b p hp
    unfold put
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      rw [h] at hp
      contradiction
    · exact hp

def fill (request : Nat → Nat → Cache → Cache) : List Query → Cache → Cache
  | [], c => c
  | (a,b)::qs, c => fill request qs (request a b c)

theorem fill_spec {d : Nat → Nat} (request : Nat → Nat → Cache → Cache)
    (qs : List Query) (c : Cache) (hv : Valid d c)
    (ok : ∀ a b, (a,b) ∈ qs → ∀ t, Valid d t → Success d t (request a b t) a b) :
    let t := fill request qs c
    Valid d t ∧ Extends c t ∧ ∀ i j, (i,j) ∈ qs → Known t i j := by
  induction qs generalizing c with
  | nil => exact ⟨hv, fun _ _ _ h => h, by simp⟩
  | cons q qs ih =>
    obtain ⟨a,b⟩ := q
    obtain ⟨hv₁,he₁,⟨r,hr⟩⟩ := ok a b (by simp) c hv
    obtain ⟨hv₂,he₂,hk⟩ := ih _ hv₁ (fun x y h => ok x y (List.mem_cons_of_mem _ h))
    refine ⟨hv₂, fun i j p h => he₂ i j p (he₁ i j p h), ?_⟩
    intro i j h
    rcases List.mem_cons.mp h with h | h
    · cases h; exact ⟨r, he₂ _ _ _ hr⟩
    · exact hk i j h

def children (i j : Nat) : List Query :=
  (List.range' (i+1) (j-i-1)).flatMap fun k => [(i,k),(k,j)]

theorem children_iff (i j a b : Nat) :
    (a,b) ∈ children i j ↔ ∃ k, i < k ∧ k < j ∧ ((a=i ∧ b=k) ∨ (a=k ∧ b=j)) := by
  simp only [children, List.mem_flatMap, List.mem_range', Nat.one_mul, List.mem_cons,
    Prod.mk.injEq, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨k,⟨r,hr,hk⟩,hp⟩
    exact ⟨k,by omega,by omega,hp⟩
  · rintro ⟨k,hk,hk',hp⟩
    exact ⟨k,⟨k-i-1,by omega,by omega⟩,hp⟩

/-- Fuel bounds the number of splits on a branch. A cache hit returns
immediately. A miss first requests the two operands of each legal cut. -/
def memo (d : Nat → Nat) : Nat → Nat → Nat → Cache → Cache
  | 0, i, j, c =>
    if c i j = none then put c i j (0,.leaf i) else c
  | s+1, i, j, c =>
    if c i j = none then
      if j = i+1 then put c i j (0,.leaf i)
      else
        let t := fill (memo d s) (children i j) c
        if t i j = none then put t i j (cell d (read t) i j) else t
    else c

theorem cache_hit (d : Nat → Nat) (s i j : Nat) (c : Cache) (h : Known c i j) :
    memo d s i j c = c := by
  obtain ⟨r,hr⟩ := h
  cases s <;> simp [memo,hr]

theorem single_best (d : Nat → Nat) (i : Nat) : Best d i (i+1) (0,.leaf i) :=
  ⟨.leaf _, fun _ _ => Nat.zero_le _⟩

theorem memo_correct (d : Nat → Nat) (s i j : Nat) (c : Cache)
    (hij : i < j) (hs : j ≤ i+s+1) (hv : Valid d c) :
    Success d c (memo d s i j c) i j := by
  induction s generalizing i j c with
  | zero =>
    have : j = i+1 := by omega
    subst j
    rw [memo]
    split
    · exact put_success hv (by assumption) (single_best d i)
    · rename_i h
      exact ⟨hv,fun _ _ _ hp => hp,Option.ne_none_iff_exists'.mp h⟩
  | succ s ih =>
    rw [memo]
    split
    · rename_i h
      split
      · subst j
        exact put_success hv h (single_best d i)
      · have hk : ∀ a b, (a,b) ∈ children i j → ∀ t, Valid d t →
            Success d t (memo d s a b t) a b := by
          intro a b hab t ht
          obtain ⟨k,hi,hj,he⟩ := (children_iff i j a b).mp hab
          exact ih a b t (by omega) (by omega) ht
        let t := fill (memo d s) (children i j) c
        obtain ⟨hv',he',hk'⟩ := fill_spec (memo d s) (children i j) c hv hk
        have hb : ∀ a b, (a,b) ∈ children i j → Best d a b (read t a b) := by
          intro a b hab
          obtain ⟨r,hr⟩ := hk' a b hab
          have hr' : t a b = some r := hr
          rw [read,hr']
          exact hv' _ _ _ hr
        have hm : Best d i j (cell d (read t) i j) := by
          apply cell_best _ _ _ _ (by omega)
          intro k hi hj
          exact ⟨hb i k ((children_iff _ _ _ _).mpr ⟨k,hi,hj,.inl ⟨rfl,rfl⟩⟩),
            hb k j ((children_iff _ _ _ _).mpr ⟨k,hi,hj,.inr ⟨rfl,rfl⟩⟩)⟩
        change Success d c (if t i j = none then put t i j (cell d (read t) i j) else t) i j
        split
        · rename_i ht
          obtain ⟨hv₂,he₂,hk₂⟩ := put_success hv' ht hm
          exact ⟨hv₂,fun a b r hr => he₂ a b r (he' a b r hr),hk₂⟩
        · rename_i ht
          exact ⟨hv',he',Option.ne_none_iff_exists'.mp ht⟩
    · rename_i h
      exact ⟨hv,fun _ _ _ hp => hp,Option.ne_none_iff_exists'.mp h⟩

theorem from_empty (d : Nat → Nat) (n : Nat) (hn : 0 < n) :
    Best d 0 n (read (memo d (n-1) 0 n (fun _ _ => none)) 0 n) := by
  obtain ⟨hv,_,⟨r,hr⟩⟩ := memo_correct d (n-1) 0 n (fun _ _ => none) hn (by omega)
    (by intro i j p h; contradiction)
  rw [read,hr]
  exact hv _ _ _ hr

end Algorithmics.Dynamic.Chain
