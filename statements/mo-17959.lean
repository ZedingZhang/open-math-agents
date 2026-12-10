import Mathlib

/-!
# Finding all partition classes whose deletion separates a fixed pair

Source: https://mathoverflow.net/questions/17959
Credit: @ZedingZhang

The input consists of a connected finite undirected graph, a partition of its
vertices, and two designated vertices. Each undirected edge appears once with
its smaller endpoint first. Its position in the edge list is unrestricted.
The map to class identifiers is surjective. The question specifies disjoint
parts and does not require each part to induce a connected subgraph. The posted
answer discusses connected parts separately.

Deleting an endpoint makes a surviving path impossible. The output is a list
of all qualifying class identifiers, in any order and without duplicates.
The time bound includes preprocessing. We use a deterministic word RAM with
logarithmic word width, the standard model for linear-time graph algorithms.
Its unit-cost instructions follow the repository's word-RAM convention in
`statements/wpc-3sum-conjecture.lean` by @Dugongue.
-/
namespace OMA.S_mo_17959

inductive Binary where
  | add | sub | mul | div | mod | and | or | xor | leftShift | rightShift

inductive Instr where
  | constant (dst value : ℕ)
  | copy (dst src : ℕ)
  | read (dst address : ℕ)
  | write (address src : ℕ)
  | binary (op : Binary) (dst lhs rhs : ℕ)
  | jump (label : ℕ)
  | ifZero (reg label : ℕ)
  | ifLess (lhs rhs label : ℕ)
  | halt

structure State where
  pc : ℕ
  regs : ℕ → ℕ
  mem : ℕ → ℕ
  halted : Bool

def binaryValue (width a b : ℕ) : Binary → ℕ
  | .add => a+b
  | .sub => a+2^width-b
  | .mul => a*b
  | .div => a/b
  | .mod => a%b
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .leftShift => a <<< (b%width)
  | .rightShift => a >>> (b%width)

def step (width : ℕ) (code : List Instr) (s : State) : State :=
  let next := {s with pc := s.pc+1}
  let storeReg := fun r value => {next with regs := Function.update s.regs r (value % 2^width)}
  if s.halted then s else
    match code[s.pc]? with
    | none | some .halt => {s with halted := true}
    | some (.constant r v) => storeReg r v
    | some (.copy r a) => storeReg r (s.regs a)
    | some (.read r a) => storeReg r (s.mem (s.regs a))
    | some (.write a r) => {next with mem := Function.update s.mem (s.regs a) (s.regs r)}
    | some (.binary op r a b) => storeReg r (binaryValue width (s.regs a) (s.regs b) op)
    | some (.jump j) => {s with pc := j}
    | some (.ifZero r j) => if s.regs r=0 then {s with pc := j} else next
    | some (.ifLess a b j) => if s.regs a<s.regs b then {s with pc := j} else next

def graph {n : ℕ} (es : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj u v := u≠v ∧ ((u,v)∈es ∨ (v,u)∈es)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- There is a surviving path with its two endpoints in the induced graph. -/
def survives {n c : ℕ} (G : SimpleGraph (Fin n)) (part : Fin n → Fin c)
    (s t : Fin n) (b : Fin c) : Prop :=
  ∃ (hs : part s≠b) (ht : part t≠b),
    (G.induce {v : Fin n | part v≠b}).Reachable ⟨s,hs⟩ ⟨t,ht⟩

/-- The header is n, edge count, part count, s and t, followed by n class
identifiers and the successive pairs of edge endpoints. -/
def inputWords {n c : ℕ} (es : List (Fin n × Fin n)) (part : Fin n → Fin c) (s t : Fin n) :
    List ℕ :=
  [n,es.length,c,s.val,t.val] ++ List.ofFn (fun v => (part v).val) ++
    es.flatMap (fun e => [e.1.val,e.2.val])

def initial (input : List ℕ) : State :=
  ⟨0,fun _ => 0,fun a => (input[a]?).getD 0,false⟩

/-- At halt register zero gives the length; memory from address zero lists
the answers. Every listed identifier corresponds to one nonempty class. -/
def correctOutput {n c : ℕ} (G : SimpleGraph (Fin n)) (part : Fin n → Fin c)
    (s t : Fin n) (st : State) : Prop :=
  ∃ L : List (Fin c), L.Nodup ∧ (∀ b, b∈L ↔ ¬survives G part s t b) ∧
    st.regs 0=L.length ∧ ∀ j : Fin L.length, st.mem j.val=(L.get j).val

theorem main :
    ∃ (code : List Instr) (C w : ℕ), 0<C ∧ 2≤w ∧
      ∀ (n c : ℕ) (es : List (Fin n × Fin n)) (part : Fin n → Fin c) (s t : Fin n),
        es.Nodup → (∀ e∈es, e.1<e.2) → Function.Surjective part → (graph es).Connected →
        let width := w*(Nat.log2 (n+es.length+2)+2)
        ∃ steps ≤ C*(n+es.length+1),
          let st := (step width code)^[steps] (initial (inputWords es part s t))
          st.halted=true ∧ correctOutput (graph es) part s t st := by
  sorry

end OMA.S_mo_17959
