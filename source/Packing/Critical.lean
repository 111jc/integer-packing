import Packing.Density

namespace Packing

/-- A spatial period L with n centers. Smaller spatial periods are allowed. -/
def HasPeriod (h n L : Nat) : Prop :=
  0 < n ∧ ∃ g : Nat → Nat, (∀ i, g (i+n) = g i) ∧
    (∀ m, Legal h (centers g) m) ∧ centers g n = L

namespace Critical

abbrev Vertex := Fin 6
abbrev Residue := Fin 6

def res (n : Nat) : Residue := ⟨n % 6, Nat.mod_lt _ (by decide)⟩
def next (r : Residue) : Residue := res (r.val+1)
def cost (s : Vertex) : Nat := #[4,5,5,10,11,12][s.val]!
@[simp] private theorem cost0 : cost 0 = 4 := by decide
@[simp] private theorem cost1 : cost 1 = 5 := by decide
@[simp] private theorem cost2 : cost 2 = 5 := by decide
@[simp] private theorem cost3 : cost 3 = 10 := by decide
@[simp] private theorem cost4 : cost 4 = 11 := by decide
@[simp] private theorem cost5 : cost 5 = 12 := by decide
def edge (s t : Vertex) : Bool :=
  match s.val with
  | 0 => t == 3 || t == 5
  | 1 => t == 2 || t == 4 || t == 5
  | 2 => t == 4 || t == 5
  | 3 => t == 0 || t == 3 || t == 4 || t == 5
  | 4 => t == 1 || t == 3 || t == 4 || t == 5
  | _ => t == 0 || t == 1 || t == 3 || t == 4 || t == 5

def code (prev here : Nat) : Vertex :=
  if here=4 then 0 else if here=5 then (if prev=5 then 2 else 1)
  else if here=10 then 3 else if here=11 then 4 else 5

theorem code_cost {u v : Nat} (hv : Allowed 4 v) : cost (code u v) ≤ v := by
  unfold Allowed at hv
  unfold code
  repeat' first | split | (solve | simp only [cost0,cost1,cost2,cost3,cost4,cost5] <;> omega)

theorem code_edge {a b c : Nat} (hbc : Allowed 4 (b+c)) (ht : 15 < a+b+c) :
    edge (code a b) (code b c) = true := by
  unfold Allowed at *
  unfold code
  repeat' first | (solve | decide) | (solve | omega) | split

private instance (h d : Nat) : Decidable (Allowed h d) := by unfold Allowed; infer_instance

theorem decode_edges : ∀ a b c : Vertex, edge a b = true → edge b c = true →
    Allowed 4 (cost a) ∧ Allowed 4 (cost a+cost b) ∧ 15 < cost a+cost b+cost c := by
  decide

/-- Row s, column t, residue r. Each row is a shortest-path potential for
edge lengths cost(v)-7 on the residue lift, shifted up by 12. Only the finite
inequalities below are used in the proof. -/
def potential (s t : Vertex) (r : Residue) : Nat :=
  let table : Array (Array (Array Nat)) := #[
    #[#[12,15,12,15,12,15],#[14,14,14,14,14,14],#[12,12,12,12,12,12],
      #[12,9,12,9,12,9],#[10,10,10,10,10,10],#[10,9,10,9,10,9]],
    #[#[13,13,13,13,13,13],#[12,15,14,12,15,14],#[12,10,13,12,10,13],
      #[10,10,10,10,10,10],#[11,10,8,11,10,8],#[10,10,8,10,10,8]],
    #[#[15,15,15,15,15,15],#[17,16,14,17,16,14],#[12,15,14,12,15,14],
      #[12,12,12,12,12,12],#[12,10,13,12,10,13],#[12,10,12,12,10,12]],
    #[#[18,15,18,15,18,15],#[17,17,17,17,17,17],#[15,15,15,15,15,15],
      #[12,15,12,15,12,15],#[13,13,13,13,13,13],#[12,13,12,13,12,13]],
    #[#[17,17,17,17,17,17],#[18,16,19,18,16,19],#[17,16,14,17,16,14],
      #[14,14,14,14,14,14],#[12,15,14,12,15,14],#[12,14,14,12,14,14]],
    #[#[18,17,18,17,18,17],#[19,17,19,19,17,19],#[17,17,15,17,17,15],
      #[14,15,14,15,14,15],#[13,15,15,13,15,15],#[12,15,14,13,14,15]]]
  table[s.val]![t.val]![r.val]!

def extra (n : Nat) : Nat := if n%6=1 then 3 else if n%6=5 then 2 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate :
    (∀ s v t : Vertex, ∀ r : Residue, edge v t = true →
      potential s t (next r)+7 ≤ potential s v r + cost v) ∧
    (∀ s : Vertex, ∀ r : Residue, potential s s 0 + extra r.val ≤ potential s s r) := by
  decide

theorem lower {n L : Nat} (hw : HasPeriod 4 n L) : 7*n + extra n ≤ L := by
  obtain ⟨hn,g,hper,hlegal,hL⟩ := hw
  have hg := (gap_test (h := 4) (by decide)).mp hlegal
  let state (i : Nat) := code (g (i+(n-1))) (g i)
  have edges (i : Nat) : edge (state i) (state (i+1)) = true := by
    let j := i+(n-1)
    have he1 : j+1=i+n := by dsimp [j]; omega
    have he2 : j+2=(i+1)+n := by dsimp [j]; omega
    have hprev : (i+1)+(n-1)=i+n := by omega
    have hnear := hg j
    rw [he1,he2,hper,hper] at hnear
    dsimp [state]
    rw [hprev,hper]
    exact code_edge (hg i).2.1 hnear.2.2
  have path (k : Nat) :
      potential (state 0) (state k) (res k)+7*k ≤
        potential (state 0) (state 0) 0 + centers g k := by
    induction k with
    | zero => simp [centers,res]
    | succ k ih =>
      have he := certificate.1 (state 0) (state k) (state (k+1)) (res k) (edges k)
      have hcost : cost (state k) ≤ g k := code_cost (hg k).1
      have hr : next (res k) = res (k+1) := by apply Fin.ext; dsimp [next,res]; omega
      rw [hr] at he
      simp only [centers]
      omega
  have hclose : state n = state 0 := by
    have hz : g n = g 0 := by simpa using hper 0
    dsimp [state]
    rw [Nat.add_comm n (n-1),hper,hz,Nat.zero_add]
  have hs := path n
  rw [hclose,hL] at hs
  have hb := certificate.2 (state 0) (res n)
  have he : extra (res n).val = extra n := by simp [extra,res]
  rw [he] at hb
  omega

def planA (i : Nat) : Vertex := if i%2=0 then 3 else 0
def planC (i : Nat) : Vertex := if i%3=0 then 4 else if i%3=1 then 1 else 2

theorem planA_edges (i : Nat) :
    edge (planA i) (planA (i+1)) = true ∧ edge (planA i) (planA 0) = true := by
  unfold planA
  simp only [Nat.zero_mod, if_pos rfl]
  repeat' first | constructor | (solve | decide) | (solve | omega) | split

theorem planC_edges (i : Nat) :
    edge (planC i) (planC (i+1)) = true ∧ edge (planC i) (planC 0) = true := by
  unfold planC
  simp only [Nat.zero_mod, if_pos rfl]
  repeat' first | constructor | (solve | decide) | (solve | omega) | split

theorem sumA (n : Nat) :
    centers (fun i => cost (planA i)) n = 7*n + (if n%2=0 then 0 else 3) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [centers,ih]
    unfold planA
    repeat' first | split | (solve | simp only [cost0,cost3] <;> omega)

theorem sumC (n : Nat) :
    centers (fun i => cost (planC i)) n =
      7*n + (if n%3=0 then 0 else if n%3=1 then 4 else 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [centers,ih]
    unfold planC
    repeat' first | split | (solve | simp only [cost1,cost2,cost4] <;> omega)

/-- Close a truncation of either infinite template at its initial state. -/
theorem close_template (v : Nat → Vertex) (n : Nat) (hn : 0<n)
    (hedge : ∀ i, edge (v i) (v (i+1)) = true ∧ edge (v i) (v 0) = true) :
    HasPeriod 4 n (centers (fun i => cost (v i)) n) := by
  let q (i : Nat) := v (i%n)
  let g (i : Nat) := cost (q i)
  have edges (i : Nat) : edge (q i) (q (i+1)) = true := by
    have hi := Nat.mod_lt i hn
    have hmod : (i+1)%n = (i%n+1)%n := (Nat.mod_add_mod i n 1).symm
    dsimp [q]
    rw [hmod]
    by_cases he : i%n+1=n
    · rw [he,Nat.mod_self]
      exact (hedge _).2
    · rw [Nat.mod_eq_of_lt (show i%n+1<n by omega)]
      exact (hedge _).1
  refine ⟨hn,g,?_,(gap_test (h := 4) (by decide)).mpr (fun i =>
    decode_edges (q i) (q (i+1)) (q (i+2)) (edges i) (edges (i+1))),?_⟩
  · intro i
    simp [g,q]
  · have he (k : Nat) (hk : k ≤ n) :
        centers g k = centers (fun i => cost (v i)) k := by
      induction k with
      | zero => rfl
      | succ k ih => simp [centers,ih (by omega),g,q,Nat.mod_eq_of_lt (show k<n by omega)]
    exact he n (Nat.le_refl _)

theorem attainable {n : Nat} (hn : 0<n) : HasPeriod 4 n (7*n + extra n) := by
  by_cases hc : n%6 = 3 ∨ n%6 = 5
  · have ht := close_template planC n hn planC_edges
    rw [sumC] at ht
    have he : (if n%3=0 then 0 else if n%3=1 then 4 else 2) = extra n := by
      unfold extra
      repeat' split
      all_goals omega
    simpa only [he] using ht
  · have ht := close_template planA n hn planA_edges
    rw [sumA] at ht
    have he : (if n%2=0 then 0 else 3) = extra n := by
      unfold extra
      repeat' split
      all_goals omega
    simpa only [he] using ht

end Critical

/-- The least possible spatial period for exactly n centers in that period. -/
theorem critical_circumference {n : Nat} (hn : 0<n) :
    HasPeriod 4 n (7*n + Critical.extra n) ∧
      ∀ L, HasPeriod 4 n L → 7*n + Critical.extra n ≤ L :=
  ⟨Critical.attainable hn, fun _ h => Critical.lower h⟩

end Packing
