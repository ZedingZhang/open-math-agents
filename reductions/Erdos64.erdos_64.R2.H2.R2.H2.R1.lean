import OMAReductions.R_Erdos64_erdos_64_R2_H2_R2

/-!
# Two- and three-vertex deletions at a triangle in the Erdős–Gyárfás problem

Credit: @ZedingZhang. The proof calls the ring-list lemma of @wchen-ai in the parent reduction.

Each triangle has two cubic vertices x, y. Each has one exterior neighbor, a or b.
The common-neighbor bound makes these ports distinct. If z is cubic as well, it
has its own distinct port c. Deleting all three vertices then leaves three pairs
of ports: a simple exterior path of length d between any two gives cycles of
both lengths d+3 and d+4. In the remaining branch we retain z and delete only
x and y. Paths from a or b to z close with 2 or 3 new edges. Paths from a to b
close with 3 new edges, or with 4 if they avoid z.

All paths in the two open problems stay in the corresponding induced complement.
A power-of-two cycle already contained in that complement settles the original
goal immediately. The remaining search asks for paths of the indicated
lengths in a graph with two or three fewer vertices.
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R2_H2_R1

open Finset SimpleGraph

theorem close_path {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.IsPath) (s : List V) (hs : s.Nodup) (hd : p.support.Disjoint s)
    (hc : (b :: (s ++ [a])).IsChain G.Adj) (hn : 3≤p.length+s.length+1) :
    (∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length=p.length+s.length+1) := by
  have ph : p.support.head? = some a := by rw [List.head?_eq_some_head p.support_ne_nil]; simp
  have pl : p.support.getLast? = some b := by rw [List.getLast?_eq_some_getLast p.support_ne_nil]; simp
  have boundary := List.isChain_cons.mp hc
  have chain : ((p.support++s)++[a]).IsChain G.Adj := by
    rw [List.append_assoc]
    apply p.isChain_adj_support.append hc.of_cons
    intro x hx y hy
    have eq : b=x := by simpa [pl] using hx
    subst x
    exact boundary.1 y hy
  have len : (p.support++s).length=p.length+s.length+1 := by simp; omega
  obtain ⟨v,c,cycle,e⟩ := OMA.E64Domination.cycle_of_ring_list (p.support++s) a (len ▸ hn)
    (List.nodup_append.mpr ⟨hp.support_nodup,hs,by rintro t ht _ hu rfl; exact hd ht hu⟩)
    (by simp [List.head?_append,ph]) chain
  exact ⟨v,c,cycle,e.trans len⟩

private theorem third_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x y z : V}
    (xy : G.Adj x y) (xz : G.Adj x z) (yz : y ≠ z) (degree : G.degree x=3) :
    ∃ a, G.Adj x a ∧ a≠y ∧ a≠z ∧ ∀ t, G.Adj x t → t=y ∨ t=z ∨ t=a := by
  classical
  have cn : (G.neighborFinset x).card=3 := (G.card_neighborFinset_eq_degree x).trans degree
  have hlt : ({y,z} : Finset V).card < (G.neighborFinset x).card := by simp [cn,yz]
  obtain ⟨a,ha,ho⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have xa := (G.mem_neighborFinset _ _).mp ha
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ho
  have same : ({y,z,a} : Finset V)=G.neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> simp [xy,xz,xa]
    · have ya : y ≠ a := Ne.symm ho.1
      have za : z ≠ a := Ne.symm ho.2
      simp [cn,yz,ya,za]
  refine ⟨a,xa,ho.1,ho.2,?_⟩
  intro t ht
  have mem := (G.mem_neighborFinset _ _).mpr ht
  rw [←same] at mem
  simpa using mem

/-- Every triangle in the edge-minimal C4-free setting supplies the patch with two cubic vertices. -/
theorem patch_exists {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (edge : ∀ ⦃u v⦄, G.Adj u v → G.degree u=3 ∨ G.degree v=3)
    (pair : ∀ u v, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1)
    {i j k : V} (ij : G.Adj i j) (jk : G.Adj j k) (ki : G.Adj k i) :
    ∃ x y z a b : V, [x,y,z,a,b].Nodup ∧ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      G.Adj x a ∧ G.Adj y b ∧ (∀ t, G.Adj x t → t=y ∨ t=z ∨ t=a) ∧
      (∀ t, G.Adj y t → t=x ∨ t=z ∨ t=b) := by
  classical
  have ordered : ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧
      G.degree x=3 ∧ G.degree y=3 := by
    by_cases hi : G.degree i=3
    · rcases edge jk with hj|hk
      · exact ⟨i,j,k,ij,ki.symm,jk,hi,hj⟩
      · exact ⟨i,k,j,ki.symm,ij,jk.symm,hi,hk⟩
    · exact ⟨j,k,i,jk,ij.symm,ki,(edge ij).resolve_left hi,(edge ki).resolve_right hi⟩
  obtain ⟨x,y,z,xy,xz,yz,hx,hy⟩ := ordered
  obtain ⟨a,xa,ay,az,nx⟩ := third_neighbor G xy xz yz.ne hx
  obtain ⟨b,yb,bx,bz,ny⟩ := third_neighbor G xy.symm yz xz.ne hy
  have ab : a ≠ b := by
    intro same
    have ha : a∈G.neighborFinset x ∩ G.neighborFinset y := by
      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr xa,
        (G.mem_neighborFinset _ _).mpr (same ▸ yb)⟩
    have hz : z∈G.neighborFinset x ∩ G.neighborFinset y := by simp [xz,yz]
    exact az (Finset.card_le_one.mp (pair x y xy.ne) a ha z hz)
  have distinct : [x,y,z,a,b].Nodup := by
    simp [xy.ne,xz.ne,xa.ne,bx.symm,yz.ne,ay.symm,yb.ne,az.symm,bz.symm,ab]
  exact ⟨x,y,z,a,b,distinct,xy,xz,yz,xa,yb,nx,ny⟩

theorem third_port {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x y z a b : V} (distinct : [x,y,z,a,b].Nodup) (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) (xa : G.Adj x a) (yb : G.Adj y b) (deg : G.degree z=3)
    (pair : ∀ u v, u≠v → (G.neighborFinset u ∩ G.neighborFinset v).card≤1) :
    ∃ c, [x,y,z,a,b,c].Nodup ∧ G.Adj z c ∧
      ∀ t, G.Adj z t → t=x ∨ t=y ∨ t=c := by
  classical
  obtain ⟨c,zc,cx,cy,rest⟩ := third_neighbor G xz.symm yz.symm xy.ne deg
  have unique_common {u v h t : V} (uv : u≠v) (uh : G.Adj u h) (vh : G.Adj v h)
      (ut : G.Adj u t) (vt : G.Adj v t) : h=t :=
    Finset.card_le_one.mp (pair _ _ uv) h (by simp [uh,vh]) t (by simp [ut,vt])
  have ac : a≠c := by
    rintro eq
    have yc := unique_common xz.ne xy yz.symm (eq ▸ xa) zc
    exact cy yc.symm
  have bc : b≠c := by
    rintro eq
    have xc := unique_common yz.ne xy.symm xz.symm (eq ▸ yb) zc
    exact cx xc.symm
  have ds := distinct
  have cz := zc.ne
  refine ⟨c,?_,zc,rest⟩
  simpa [List.nodup_cons,List.mem_cons,not_or,cx.symm,cy.symm,cz,ac,bc] using ds

theorem boundary_lifts {V : Type*} {G : SimpleGraph V} {x y z a b : V} (distinct : [x,y,z,a,b].Nodup) (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) (xa : G.Adj x a) (yb : G.Adj y b) {m : ℕ}
    (hm : 3 ≤ m) (h :
    let route (u v : V) (avoidZ : Bool) (extra : ℕ) : Prop :=
      ∃ p : G.Walk u v, p.IsPath ∧ x∉p.support ∧ y∉p.support ∧
        (avoidZ=true → z∉p.support) ∧ p.length+extra=m
    route a z false 2 ∨ route b z false 2 ∨ route a z false 3 ∨ route b z false 3 ∨
      route a b false 3 ∨ route a b true 4) : (∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length=m) := by
  have ds := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at ds
  rcases h with h|h|h|h|h|h <;> obtain ⟨p,hp,hx,hy,hz,rfl⟩ := h
  · simpa using close_path p hp [x] (by simp) (by simpa [List.disjoint_iff_ne] using hx)
      (by simp [xz.symm,xa]) (by simpa using hm)
  · simpa using close_path p hp [y] (by simp) (by simpa [List.disjoint_iff_ne] using hy)
      (by simp [yz.symm,yb]) (by simpa using hm)
  · simpa using close_path p hp [y,x] (by simp_all [ne_comm]) (by simp_all)
      (by simp [yz.symm,xy.symm,xa]) (by simp)
  · simpa using close_path p hp [x,y] (by simp_all) (by simp_all)
      (by simp [xz.symm,xy,yb]) (by simp)
  · simpa using close_path p hp [y,x] (by simp_all [ne_comm]) (by simp_all)
      (by simp [yb.symm,xy.symm,xa]) (by simp)
  · have hn := hz rfl
    simpa using close_path p hp [y,z,x] (by simp_all [ne_comm]) (by simp_all)
      (by simp [yb.symm,yz,xz.symm,xa]) (by simp)

theorem triangle_routes {V : Type*} {G : SimpleGraph V} {u v i j k : V} (p : G.Walk u v)
    (hp : p.IsPath) (hi : i∉p.support) (hj : j∉p.support) (hk : k∉p.support)
    (iu : G.Adj i u) (jv : G.Adj j v) (ij : G.Adj i j) (ik : G.Adj i k) (jk : G.Adj j k) :
    (∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length=p.length+3) ∧ (∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length=p.length+4) := by
  constructor
  · simpa using close_path p hp [j,i] (by simp [ij.ne.symm]) (by simp [hj,hi])
      (by simp [jv.symm,ij.symm,iu]) (by simp)
  · simpa using close_path p hp [j,k,i] (by simp [jk.ne,ij.ne.symm,ik.ne.symm]) (by simp [hj,hk,hi])
      (by simp [jv.symm,jk,ik.symm,iu]) (by simp)

theorem three_port_lifts {V : Type*} {G : SimpleGraph V} {x y z a b : V} (xy : G.Adj x y) (xz : G.Adj x z)
    (yz : G.Adj y z) (xa : G.Adj x a) (yb : G.Adj y b) {c : V}
    (zc : G.Adj z c) {m : ℕ} (h :
    let route (u v : V) : Prop :=
      ∃ p : G.Walk u v, p.IsPath ∧ x∉p.support ∧ y∉p.support ∧ z∉p.support ∧
        (p.length+3=m ∨ p.length+4=m)
    route a b ∨ route a c ∨ route b c) : (∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length=m) := by
  rcases h with h|h|h <;> obtain ⟨p,hp,hx,hy,hz,he⟩ := h
  · have h := triangle_routes p hp hx hy hz xa yb xy xz yz
    rcases he with rfl|rfl <;> tauto
  · have h := triangle_routes p hp hx hz hy xa zc xz xy yz.symm
    rcases he with rfl|rfl <;> tauto
  · have h := triangle_routes p hp hy hz hx yb zc yz xy.symm xz.symm
    rcases he with rfl|rfl <;> tauto

/-- Delete the whole cubic triangle and search for a path between two exterior ports. -/
def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  10 ≤ n →
  (¬ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8) →
  (∀ e : (Fin 3 ⊕ Fin 3) ↪ Fin n,
    (∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j))) →
    (∀ i, G.Adj (e (.inl i)) (e (.inr i))) →
    G.degree (e (.inr 0))+G.degree (e (.inr 1))+G.degree (e (.inr 2))+1 ≤ n) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ p : Fin m ↪ Fin n,
    (∀ i, G.Adj (p i) (p (i+1))) → ∀ (s : Finset (Fin m)) (e : Fin m → Fin n),
    (∀ i ∈ s, G.degree (e i) = 3) → (∀ i ∈ s, ∀ j, e i ≠ p j) →
    (∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1))) →
    ∀ k : ℕ, 2 ≤ k → m < 2^k → m+s.card < 2^k) →
  (∀ D : Finset (Fin n), D.card ≤ 6 → ∃ v ∉ D, ∀ d ∈ D, ¬ G.Adj v d) →
  ∀ x y z a b : Fin n, [x,y,z,a,b].Nodup → G.Adj x y → G.Adj x z → G.Adj y z →
  G.Adj x a → G.Adj y b → (∀ t, G.Adj x t → t=y ∨ t=z ∨ t=a) →
  (∀ t, G.Adj y t → t=x ∨ t=z ∨ t=b) →
  G.degree z=3 → ∀ c, [x,y,z,a,b,c].Nodup → G.Adj z c → (∀ t, G.Adj z t → t=x ∨ t=y ∨ t=c) →
  ¬ (∃ (k : ℕ) (v : Fin n) (p : G.Walk v v), 2≤k ∧ p.IsCycle ∧ p.length=2^k ∧ p.support.Disjoint [x,y,z]) →
  ∃ k : ℕ, 2≤k ∧
    let route (u v : Fin n) : Prop :=
      ∃ p : G.Walk u v, p.IsPath ∧ x∉p.support ∧ y∉p.support ∧ z∉p.support ∧
        (p.length+3=2^k ∨ p.length+4=2^k)
    route a b ∨ route a c ∨ route b c

/-- Keep the higher-degree corner and search the complement of the two cubic vertices. -/
def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
  3 ≤ G.minDegree →
  (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
  (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
  (∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
  (∀ C : Finset (Fin n), C.Nonempty → (∃ x, x ∉ C) →
    (∀ ⦃a b⦄, a ∈ C → G.Adj a b → G.degree b = 3 → b ∈ C) →
    ∃ v ∉ C, 4 ≤ G.degree v ∧ G.degree v - 2 ≤ ((G.neighborFinset v) ∩ C).card) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ e : Fin (2*m) ↪ Fin n,
    (∀ i, G.Adj (e i) (e (i+1))) →
    ¬ (∀ i : Fin m, G.Adj (e ⟨2*i.val,by omega⟩)
      (e ⟨2*(i+1).val,by have := (i+1).isLt; omega⟩))) →
  2*n ≤ 3*(univ.filter (fun x => G.degree x = 3)).card →
  10 ≤ n →
  (¬ ∃ v, ∃ c : G.Walk v v, c.IsCycle ∧ c.length = 8) →
  (∀ e : (Fin 3 ⊕ Fin 3) ↪ Fin n,
    (∀ i j, i ≠ j → G.Adj (e (.inl i)) (e (.inl j))) →
    (∀ i, G.Adj (e (.inl i)) (e (.inr i))) →
    G.degree (e (.inr 0))+G.degree (e (.inr 1))+G.degree (e (.inr 2))+1 ≤ n) →
  (∀ (m : ℕ) [NeZero m], 3 ≤ m → ∀ p : Fin m ↪ Fin n,
    (∀ i, G.Adj (p i) (p (i+1))) → ∀ (s : Finset (Fin m)) (e : Fin m → Fin n),
    (∀ i ∈ s, G.degree (e i) = 3) → (∀ i ∈ s, ∀ j, e i ≠ p j) →
    (∀ i ∈ s, G.Adj (p i) (e i) ∧ G.Adj (e i) (p (i+1))) →
    ∀ k : ℕ, 2 ≤ k → m < 2^k → m+s.card < 2^k) →
  (∀ D : Finset (Fin n), D.card ≤ 6 → ∃ v ∉ D, ∀ d ∈ D, ¬ G.Adj v d) →
  ∀ x y z a b : Fin n, [x,y,z,a,b].Nodup → G.Adj x y → G.Adj x z → G.Adj y z →
  G.Adj x a → G.Adj y b → (∀ t, G.Adj x t → t=y ∨ t=z ∨ t=a) →
  (∀ t, G.Adj y t → t=x ∨ t=z ∨ t=b) →
  4 ≤ G.degree z → ¬ (∃ (k : ℕ) (v : Fin n) (p : G.Walk v v), 2≤k ∧ p.IsCycle ∧ p.length=2^k ∧ p.support.Disjoint [x,y]) →
  ∃ k : ℕ, 2≤k ∧
    let route (u v : Fin n) (avoidZ : Bool) (extra : ℕ) : Prop :=
      ∃ p : G.Walk u v, p.IsPath ∧ x∉p.support ∧ y∉p.support ∧
        (avoidZ=true → z∉p.support) ∧ p.length+extra=2^k
    route a z false 2 ∨ route b z false 2 ∨ route a z false 3 ∨ route b z false 3 ∨
      route a b false 3 ∨ route a b true 4

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R2.H2 := by
  intro cubic mixed n G inst md edge nbr pair cut tri ring many size no8 port detour dom
  obtain ⟨i,j,k,ij,jk,ki⟩ := tri
  obtain ⟨x,y,z,a,b,distinct,xy,xz,yz,xa,yb,nx,ny⟩ := patch_exists G edge pair ij jk ki
  by_cases hz : G.degree z=3
  · by_cases outside : (∃ (k : ℕ) (v : Fin n) (p : G.Walk v v), 2≤k ∧ p.IsCycle ∧ p.length=2^k ∧ p.support.Disjoint [x,y,z])
    · obtain ⟨k,v,p,hk,hp,he,_⟩ := outside
      exact ⟨k,v,p,hk,hp,he⟩
    obtain ⟨c,nd,zc,rest⟩ := third_port distinct xy xz yz xa yb hz pair
    obtain ⟨k,hk,trace⟩ := cubic n G md (fun {_ _} h => edge h) nbr pair cut ring many size no8 port detour dom x y z a b distinct xy xz yz xa yb nx ny hz c nd zc rest outside
    obtain ⟨v,p,hp,he⟩ := three_port_lifts xy xz yz xa yb zc trace
    exact ⟨k,v,p,hk,hp,he⟩
  · by_cases outside : (∃ (k : ℕ) (v : Fin n) (p : G.Walk v v), 2≤k ∧ p.IsCycle ∧ p.length=2^k ∧ p.support.Disjoint [x,y])
    · obtain ⟨k,v,p,hk,hp,he,_⟩ := outside
      exact ⟨k,v,p,hk,hp,he⟩
    have mdz := md.trans (G.minDegree_le_degree z)
    obtain ⟨k,hk,trace⟩ := mixed n G md (fun {_ _} h => edge h) nbr pair cut ring many size no8 port detour dom x y z a b distinct xy xz yz xa yb nx ny (by omega) outside
    have hlen : 3 ≤ 2^k := by
      have h := Nat.pow_le_pow_right (by decide : 0<2) hk
      exact (by decide : 3≤2^2).trans h
    obtain ⟨v,p,hp,he⟩ := boundary_lifts distinct xy xz yz xa yb hlen trace
    exact ⟨k,v,p,hk,hp,he⟩

end OMA.R_Erdos64_erdos_64_R2_H2_R2_H2_R1
