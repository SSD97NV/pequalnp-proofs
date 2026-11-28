import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_54113_not_aux.Core

def positives : List ℕ := [1,2,3,5,6,7,9,10,12]
def negatives : List ℕ := [0,4,8,11,13,14,15]

def anyBag (s : Multiset ℕ) (f : ℕ → Bool) : Bool :=
  Quot.liftOn s (fun l : List ℕ => l.any f) (fun _ _ p => p.any_eq)

theorem anyBag_true (s : Multiset ℕ) (f : ℕ→Bool) : anyBag s f=true ↔ ∃ x∈s, f x=true := by
  induction s using Quot.inductionOn with
  | _ l => exact List.any_eq_true

def separated (s : Multiset ℕ) : Bool := positives.all fun r =>
  negatives.all fun t => anyBag s fun w => w.testBit r && !(w.testBit t)

def possible : ℕ → Multiset ℕ → Bool
  | 0,s => separated s
  | k+1,s => separated s && anyBag s (fun a => anyBag (s.erase a) fun b =>
      decide (a≤b) && (let tail := (s.erase a).erase b
        possible k ((a &&& b) ::ₘ tail) || possible k ((a ||| b) ::ₘ tail)))

def inputTables : List ℕ := [15,240,3840,61440,4369,8738,17476,34952]
def start : Multiset ℕ := inputTables

theorem sepOf {s : Multiset ℕ} (h : ∀ r∈positives,∀ t∈negatives,
    ∃ w∈s, w.testBit r=true ∧ w.testBit t=false) : separated s=true := by
  simpa [separated,List.all_eq_true,anyBag_true] using h

theorem fromMerge {k a b : ℕ} {more : Multiset ℕ} (sep : separated (a ::ₘ b ::ₘ more)=true)
    (sub : possible k ((a &&& b) ::ₘ more)=true ∨ possible k ((a ||| b) ::ₘ more)=true) :
    possible (k+1) (a ::ₘ b ::ₘ more)=true := by
  have ordered {x y : ℕ} (xy : x≤y) (s : Multiset ℕ) (ok : separated (x ::ₘ y ::ₘ s)=true)
      (rec : possible k ((x &&& y) ::ₘ s)=true ∨ possible k ((x ||| y) ::ₘ s)=true) :
      possible (k+1) (x ::ₘ y ::ₘ s)=true := by
    simp only [possible,Bool.and_eq_true,anyBag_true,decide_eq_true_iff]
    refine ⟨ok,x,by simp,y,by simp,xy,?_⟩
    simpa using rec
  rcases le_total a b with ab|ba
  · exact ordered ab more sep sub
  · rw [Multiset.cons_swap a b] at sep ⊢
    exact ordered ba more sep (by simpa only [Nat.and_comm b a,Nat.or_comm b a] using sub)

def full : ℕ := 65535
def gateTable (g : Gate) (w : ℕ → ℕ) : ℕ :=
  match g.inputs with
  | [] => match g.op with | .and => full | _ => 0
  | [a] => w a
  | a::b::_ => match g.op with | .and => w a &&& w b | _ => w a ||| w b

def trace (n : ℕ) (gs : List Gate) (w : ℕ → ℕ) (o : ℕ) : ℕ :=
  match gs with
  | [] => w o
  | g::tail => trace (n+1) tail (Function.update w n (gateTable g w)) o

def expand (T : Finset ℕ) (n : ℕ) (g : Gate) :=
  if n∈T then T.erase n ∪ g.inputs.toFinset else T

def cut (n : ℕ) (gs : List Gate) (o : ℕ) : Finset ℕ :=
  match gs with
  | [] => {o}
  | g::tail => expand (cut (n+1) tail o) n g

def legal (g : Gate) := (g.op=.and ∨ g.op=.or) ∧ g.inputs.length≤2

theorem fullBit {r : ℕ} (h : r<16) : full.testBit r = true := by
  have all : ∀ i : Fin 16, full.testBit i.val=true := by decide
  exact all ⟨r,h⟩

theorem gateBit (g : Gate) (w : ℕ → ℕ) {r} (hr : r<16) (ok : legal g) :
    (gateTable g w).testBit r = g.op.eval (g.inputs.map fun i => (w i).testBit r) := by
  have ar := ok.2
  rcases inputs : g.inputs with _ | ⟨a,_|⟨b,more⟩⟩
  · rcases ok.1 with op|op <;> simp [gateTable,inputs,op,GateOp.eval,fullBit hr]
  · rcases ok.1 with op|op <;> simp [gateTable,inputs,op,GateOp.eval]
  · have empty : more=[] := by simpa [inputs] using ar
    subst more
    rcases ok.1 with op|op <;> simp [gateTable,inputs,op,GateOp.eval,Nat.testBit_and,Nat.testBit_or]

theorem gateOrder (g : Gate) (w : ℕ→ℕ) {r t} (hr : r<16) (ht : t<16) (ok : legal g)
    (mon : ∀ i∈g.inputs, (w i).testBit r=true → (w i).testBit t=true) :
    (gateTable g w).testBit r=true → (gateTable g w).testBit t=true := by
  rw [gateBit g w hr ok,gateBit g w ht ok]
  rcases ok.1 with op|op
  · simp only [op,GateOp.eval,List.all_map,Function.id_comp,List.all_eq_true]
    exact fun h i hi => mon i hi (h i hi)
  · simp only [op,GateOp.eval,List.any_map,Function.id_comp,List.any_eq_true]
    rintro ⟨i,hi,h⟩
    exact ⟨i,hi,mon i hi h⟩

theorem traceOrder (gs : List Gate) (hg : ∀ g∈gs, legal g) (n o : ℕ) (w : ℕ→ℕ)
    {r t} (hr : r<16) (ht : t<16)
    (mon : ∀ i∈cut n gs o, (w i).testBit r=true → (w i).testBit t=true) :
    (trace n gs w o).testBit r=true → (trace n gs w o).testBit t=true := by
  induction gs generalizing n w with
  | nil => exact mon o (by simp [cut])
  | cons g gs ih =>
    let T := cut (n+1) gs o
    apply ih (fun z hz => hg _ (List.mem_cons_of_mem _ hz)) (n+1) (Function.update w n (gateTable g w))
    intro i hi
    change i∈T at hi
    change ∀ i∈expand T n g, _ at mon
    by_cases eq : i=n
    · subst i
      simp only [Function.update_self]
      apply gateOrder g w hr ht (hg _ List.mem_cons_self)
      intro u hu
      exact mon u (by simp [expand,hi,hu])
    · rw [Function.update_of_ne eq]
      apply mon i
      by_cases live : n∈T
      · exact (by simp [expand,live,hi,eq])
      · simpa [expand,live] using hi

theorem cutBound (gs : List Gate) (hg : ∀ g∈gs, legal g) (n o : ℕ) : (cut n gs o).card ≤ gs.length+1 := by
  induction gs generalizing n with
  | nil => simp [cut]
  | cons g gs ih =>
    let T := cut (n+1) gs o
    have bound : T.card≤gs.length+1 := ih (fun z hz => hg _ (List.mem_cons_of_mem _ hz)) _
    change (expand T n g).card≤_
    have ar := (hg g List.mem_cons_self).2
    by_cases live : n∈T
    · have rem := Finset.card_erase_add_one live
      have cost := Finset.card_union_le (T.erase n) g.inputs.toFinset
      have args := g.inputs.toFinset_card_le
      simp only [expand,ite_eq_left live,List.length_cons]
      omega
    · simpa [expand,live] using bound.trans (Nat.le_succ _)

def separatedAt (n : ℕ) (gs : List Gate) (w : ℕ→ℕ) (o : ℕ) : Prop :=
  ∀ r∈positives,∀ t∈negatives,(trace n gs w o).testBit r=true ∧ (trace n gs w o).testBit t=false

theorem scanSep (gs : List Gate) (hg : ∀ g∈gs, legal g) (n o : ℕ) (w : ℕ→ℕ)
    (hits : separatedAt n gs w o) : separated ((cut n gs o).val.map w)=true := by
  apply sepOf
  intro r hr t ht
  have rp : r<16 := (by decide : ∀ z∈positives,z<16) r hr
  have tp : t<16 := (by decide : ∀ z∈negatives,z<16) t ht
  by_contra! no
  obtain ⟨pos,neg⟩ := hits r hr t ht
  have out := traceOrder gs hg n o w rp tp (fun i hi on => by
    have off := no (w i) (Multiset.mem_map_of_mem w hi) on
    simpa using off) pos
  simp_all

theorem tightStep (T : Finset ℕ) (n k : ℕ) (g : Gate) (arity : g.inputs.length≤2)
    (upper : T.card≤k+1) (tight : (expand T n g).card=k+2) :
    ∃ a b, g.inputs=[a,b] ∧ a≠b ∧ n∈T ∧ a∉T.erase n ∧ b∉T.erase n ∧ T.card=k+1 ∧
      expand T n g = insert a (insert b (T.erase n)) := by
  have live : n∈T := by
    by_contra miss
    simp [expand,miss] at tight
    omega
  let R := T.erase n
  have rem : R.card+1=T.card := Finset.card_erase_add_one live
  have use := Finset.card_union_le R g.inputs.toFinset
  have count := g.inputs.toFinset_card_le
  have eq : (R ∪ g.inputs.toFinset).card=k+2 := by simpa [expand,live,R] using tight
  have len : g.inputs.length=2 := by omega
  obtain ⟨a,b,ab⟩ := List.length_eq_two.mp len
  have form : expand T n g = insert a (insert b R) := by
    ext v
    simp [expand,live,ab,R]
  have high : R.card+1 < (insert a (insert b R)).card := by rw [← form,tight];omega
  have ai : a ∉ insert b R := by
    intro yes
    rw [Finset.insert_eq_of_mem yes] at high
    exact (Nat.not_lt_of_ge (Finset.card_insert_le b R)) high
  have bi : b ∉ R := by
    intro yes
    rw [Finset.insert_eq_of_mem yes] at high
    exact (Nat.not_lt_of_ge (Finset.card_insert_le a R)) high
  have ane : a≠b := fun e => ai (by simp [e])
  exact ⟨a,b,ab,ane,live,fun h => ai (Finset.mem_insert_of_mem h),bi,by omega,form⟩

theorem follows (gs : List Gate) (hg : ∀ g∈gs, legal g) (n o : ℕ) (w : ℕ→ℕ)
    (tight : (cut n gs o).card=gs.length+1) (hits : separatedAt n gs w o) :
    possible gs.length ((cut n gs o).val.map w)=true := by
  have sep := scanSep gs hg n o w hits
  induction gs generalizing n w with
  | nil => exact sep
  | cons g gs ih =>
    let T := cut (n+1) gs o
    let R := T.erase n
    let v := gateTable g w
    let w' := Function.update w n v
    have ok := hg g List.mem_cons_self
    have rest : ∀ z∈gs,legal z := fun z hz => hg _ (List.mem_cons_of_mem _ hz)
    obtain ⟨a,b,ab,ne,live,ha,hb,bound,eq⟩ := tightStep T n gs.length g ok.2 (cutBound gs rest _ o) tight
    have src : ((cut n (g::gs) o).val.map w) = w a ::ₘ w b ::ₘ R.val.map w := by
      change (expand T n g).val.map w = _
      rw [eq,Finset.insert_val_of_notMem (by simp [ne,ha]), Finset.insert_val_of_notMem hb]
      simp [R]
    have tgt : T.val.map w' = v ::ₘ R.val.map w := by
      have teq : T=insert n R := (Finset.insert_erase live).symm
      calc
        _ = (insert n R).val.map w' := congrArg (fun S : Finset ℕ => S.val.map w') teq
        _ = v ::ₘ R.val.map w' := by rw [Finset.insert_val_of_notMem (by simp [R]),Multiset.map_cons];simp [w']
        _ = _ := by
          apply congrArg (Multiset.cons v)
          apply Multiset.map_congr rfl
          intro i hi
          exact Function.update_of_ne (Finset.mem_erase.mp hi).1 v w
    have hh : separatedAt (n+1) gs w' o := hits
    have sub := ih rest (n+1) w' bound hh (scanSep gs rest _ _ _ hh)
    change possible gs.length (T.val.map w')=true at sub
    rw [tgt] at sub
    rw [src] at sep ⊢
    apply fromMerge sep
    rcases ok.1 with op|op
    · left
      have same : v=w a &&& w b := by
        change gateTable g w=_
        simp [gateTable,op,ab]
      simpa [same] using sub
    · right
      have same : v=w a ||| w b := by simp [v,gateTable,op,ab]
      simpa [same] using sub

set_option maxRecDepth 80000 in
theorem noMerges : possible 7 start=false := by decide +kernel

def raw (i : ℕ) := inputTables.getD i 0

theorem traceEval (gs : List Gate) (ok : ∀ g∈gs,legal g) (o r : ℕ) (hr : r<16)
    (l : List Bool) (w : ℕ→ℕ) (agree : ∀ i,(w i).testBit r=l.getD i false) :
    (trace l.length gs w o).testBit r =
    (gs.foldl (fun s g => s++[g.op.eval (g.inputs.map fun i => s.getD i false)]) l).getD o false := by
  induction gs generalizing l w with
  | nil => exact agree o
  | cons g gs ih =>
    let value := g.op.eval (g.inputs.map fun i => l.getD i false)
    let l' := l++[value]
    have hlen : l'.length=l.length+1 := by simp [l']
    have bit : (gateTable g w).testBit r=value := by rw [gateBit g w hr (ok _ List.mem_cons_self)]; simp only [agree,value]
    change (trace (l.length+1) gs _ o).testBit r = (List.foldl _ l' gs).getD o false
    rw [← hlen]
    apply ih (fun t ht => ok _ (List.mem_cons_of_mem _ ht))
    intro i
    by_cases eq : i=l.length
    · subst i
      simpa [l',List.getD_eq_getElem?_getD] using bit
    · rw [Function.update_of_ne eq,agree]
      by_cases low : i<l.length
      · exact (List.getD_append _ _ _ _ low).symm
      · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]

theorem initial (C : Circuit) (hm : Monotone2 C)
    (rep : Represents (fun u v : Fin 4 => (5870 : ℕ).testBit (4*u.val+v.val)) C) :
    separatedAt 8 C.gates raw C.output := by
  have legalAll : ∀ g∈C.gates,legal g := by
    intro g hg
    exact ⟨by simpa using (hm g hg).1,(hm g hg).2⟩
  have finiteEq : ∀ u v : Fin 4,∀ j : Fin 8, (raw j.val).testBit (4*u.val+v.val)=(oneEach u v).getD j.val false := by decide
  have atRow (u v : Fin 4) :
      (trace 8 C.gates raw C.output).testBit (4*u.val+v.val)=(5870 : ℕ).testBit (4*u.val+v.val) := by
    have len : (oneEach u v).length=8 := by simp [oneEach]
    have h := traceEval C.gates legalAll C.output (4*u.val+v.val) (by omega) (oneEach u v) raw (fun j => by
      by_cases inside : j<8
      · exact finiteEq u v ⟨j,inside⟩
      · have nil : raw j=0 := List.getD_eq_default _ _ (by change 8≤j;omega)
        rw [List.getD_eq_default _ _ (by omega : (oneEach u v).length≤j),nil]
        simp)
    rw [len] at h
    exact h.trans (rep u v)
  intro r hr t ht
  have allP : ∀ k∈positives,∃ u v : Fin 4, k=4*u.val+v.val ∧ (5870 : ℕ).testBit k=true := by decide
  have allN : ∀ k∈negatives,∃ u v : Fin 4, k=4*u.val+v.val ∧ (5870 : ℕ).testBit k=false := by decide
  obtain ⟨u,v,rfl,pos⟩ := allP r hr
  obtain ⟨a,b,rfl,neg⟩ := allN t ht
  exact ⟨(atRow u v).trans pos,(atRow a b).trans neg⟩

theorem lower : ¬RepSizeAtMost (fun u v : Fin 4 => (5870 : ℕ).testBit (4*u.val+v.val)) 7 := by
  rintro ⟨C,hm,small,rep⟩
  have good : ∀ g∈C.gates,legal g := by
    intro g hg
    exact ⟨by simpa using (hm g hg).1,(hm g hg).2⟩
  have hits := initial C hm rep
  let S := cut 8 C.gates C.output
  have needed : ∀ i : Fin 8, ∃ r∈positives,∃ t∈negatives,∀ j : Fin 8,j≠i →
      (raw j.val).testBit r=true → (raw j.val).testBit t=true := by decide
  have all : Finset.range 8 ⊆ S := by
    intro i hi
    let j : Fin 8 := ⟨i,Finset.mem_range.mp hi⟩
    by_contra miss
    obtain ⟨r,hr,t,ht,mon⟩ := needed j
    obtain ⟨pos,neg⟩ := hits r hr t ht
    have rp := (by decide : ∀ k∈positives,k<16) r hr
    have tp := (by decide : ∀ k∈negatives,k<16) t ht
    have bad := traceOrder C.gates good 8 C.output raw rp tp (fun k hk => by
      by_cases inside : k<8
      · apply mon ⟨k,inside⟩
        intro eq
        have equal : k=i := congrArg Fin.val eq
        exact miss (equal ▸ hk)
      · have nil : raw k=0 := List.getD_eq_default _ _ (by change 8≤k;omega)
        simp [nil]) pos
    simp_all
  have price : 8≤S.card := by simpa using Finset.card_le_card all
  have limit : S.card≤C.gates.length+1 := cutBound _ good _ _
  change C.gates.length≤7 at small
  have sz : C.gates.length=7 := by omega
  have eq : Finset.range 8=S := Finset.eq_of_subset_of_card_le all (by simp;omega)
  have ok := follows C.gates good 8 C.output raw (by change S.card=_;omega) hits
  change possible C.gates.length (S.val.map raw)=true at ok
  rw [sz,←eq] at ok
  have masks : (Finset.range 8).val.map raw=start := by decide
  rw [masks,noMerges] at ok
  contradiction

end PEqualNP.Outside.L_meta_54113_not_aux.Core

namespace PEqualNP.Outside.L_meta_54113_not_aux.Transfer.Restriction

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
open PEqualNP.MetaComplexity.NestedCover

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wires_eq (C : Circuit) (x : List Bool) : C.wires x = wiresFrom C.gates x := rfl

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_start (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_start gs w
  rw [ht]; simp [hl]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

abbrev Stat : Type := Bool ⊕ ℕ

def Stat.val (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | _ => (none, Sum.inl false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or) (hlen : ins.length ≤ 2)
    (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Sum.inl false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Sum.inl false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_start r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Sum.inl false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Sum.inl false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_count (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (elim n gs acc).2.length + gs.countP (fun g => decide (k ∈ g.inputs))
      ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _; simp [elim]
  | cons g gs ih =>
    intro acc hok hk hc
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (by simp [elimStep]; omega)
      (by
        obtain ⟨c, hc⟩ := hc
        refine ⟨c, ?_⟩
        simp only [elimStep]
        rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
    rw [h3, List.length_cons, List.countP_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1
        · simpa using hnok.2
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      simp only [hkg, decide_true, ite_true]
      omega
    · have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      simp only [hkg, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem getD_ofFn' {α : Type} (m : ℕ) (f : Fin m → α) (d : α) (j : Fin m) :
    (List.ofFn f).getD j.val d = f j := by
  simp [List.getD_eq_getElem?_getD]

end PEqualNP.Outside.L_meta_54113_not_aux.Transfer.Restriction

namespace PEqualNP.Outside.L_meta_54113_not_aux.Transfer.WireEval

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover

def stepWire (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

lemma wires_eq_foldl (C : Circuit) (x : List Bool) :
    C.wires x = C.gates.foldl stepWire x := rfl

lemma foldl_length (gs : List Gate) (w : List Bool) :
    (gs.foldl stepWire w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [stepWire]
    omega

lemma foldl_getD_lt2 (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (gs.foldl stepWire w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hlt : i < (stepWire w g).length := by simp [stepWire]; omega
    rw [ih (stepWire w g) hlt]
    simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

lemma getD_ge (w : List Bool) (i : ℕ) (hi : w.length ≤ i) : w.getD i false = false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

lemma foldl_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (gs.foldl stepWire w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i =>
        if i < w.length + j then (gs.foldl stepWire w).getD i false else false) := by
  induction gs generalizing w j with
  | nil => simp at hj
  | cons g gs ih =>
    rw [List.foldl_cons]
    cases j with
    | zero =>
      have h1 : w.length < (stepWire w g).length := by simp [stepWire]
      rw [Nat.add_zero, foldl_getD_lt2 gs (stepWire w g) w.length h1]
      simp only [List.getElem_cons_zero]
      have h2 : (stepWire w g).getD w.length false =
          g.op.eval (g.inputs.map fun i => w.getD i false) := by
        simp [stepWire, List.getD_eq_getElem?_getD]
      rw [h2]
      congr 1
      apply List.map_congr_left
      intro i _
      by_cases hi : i < w.length
      · rw [ite_eq_left hi, foldl_getD_lt2 gs (stepWire w g) i (by simp [stepWire]; omega)]
        simp [stepWire, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · rw [ite_eq_right hi]; exact getD_ge w i (by omega)
    | succ j =>
      have hj' : j < gs.length := by simpa using hj
      have key := ih (stepWire w g) j hj'
      have hl : (stepWire w g).length = w.length + 1 := by simp [stepWire]
      rw [hl] at key
      have e : w.length + (j + 1) = w.length + 1 + j := by omega
      simp only [List.getElem_cons_succ]
      rw [e]
      exact key

def val (C : Circuit) (x : List Bool) (u : ℕ) : Bool := (C.wires x).getD u false

lemma eval_eq_val (C : Circuit) (x : List Bool) : C.eval x = val C x C.output := rfl

lemma gateAt_eq {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma gateAt_mem {C : Circuit} {j : ℕ} (hj : j < C.gates.length) : gateAt C j ∈ C.gates := by
  rw [gateAt_eq hj]; exact List.getElem_mem hj

lemma val_input {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ} (hu : u < n) :
    val C x u = x.getD u false := by
  unfold val; rw [wires_eq_foldl]; exact foldl_getD_lt2 _ _ _ (by omega)

lemma val_ge {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {u : ℕ}
    (hu : n + C.gates.length ≤ u) : val C x u = false := by
  unfold val; apply getD_ge; rw [wires_eq_foldl, foldl_length]; omega

lemma val_gate {n : ℕ} {C : Circuit} {x : List Bool} (hx : x.length = n) {j : ℕ}
    (hj : j < C.gates.length) :
    val C x (n + j) = (gateAt C j).op.eval ((gateAt C j).inputs.map fun i =>
      if i < n + j then val C x i else false) := by
  subst hx
  rw [gateAt_eq hj]
  exact foldl_getD_gate C.gates x j hj

def OpMono (R : Bool → Bool → Prop) : Prop :=
  ∀ (op : GateOp), (op = GateOp.and ∨ op = GateOp.or) → ∀ (l : List ℕ) (f g : ℕ → Bool),
    (∀ i ∈ l, R (f i) (g i)) → R (op.eval (l.map f)) (op.eval (l.map g))

lemma opMono_eq : OpMono Eq := by
  intro op _ l f g h
  rw [List.map_congr_left h]

lemma opMono_imp : OpMono (fun a b => a = true → b = true) := by
  intro op hop l f g h
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro h1 i hi; exact h i hi (h1 i hi)
  · simp only [GateOp.eval, List.any_map, List.any_eq_true, Function.comp_apply, id_eq]
    rintro ⟨i, hi, h1⟩; exact ⟨i, hi, h i hi h1⟩

lemma mono_ops {C : Circuit} (hM : Monotone2 C) :
    ∀ k < C.gates.length, (gateAt C k).op = GateOp.and ∨ (gateAt C k).op = GateOp.or := by
  intro k hk
  exact (hM _ (gateAt_mem hk)).1

end PEqualNP.Outside.L_meta_54113_not_aux.Transfer.WireEval

namespace PEqualNP.Outside.L_meta_54113_not_aux.Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

open PEqualNP.Outside.L_meta_54113_not_aux.Transfer.Restriction PEqualNP.Outside.L_meta_54113_not_aux.Transfer.WireEval

def pull {n m : ℕ} (source : Fin n → Option (Fin m)) (y : Fin m → Bool) (i : Fin n) : Bool :=
  ((source i).map y).getD false

def code {n m : ℕ} (source : Fin n → Option (Fin m)) (i : Fin n) : Stat :=
  match source i with
  | none => Sum.inl false
  | some j => Sum.inr j.val

theorem deleteInput {n m : ℕ} (C : Circuit) (mono : Monotone2 C) (source : Fin n → Option (Fin m))
    (p : Fin n) (removed : source p = none) (reader : ∃ g ∈ C.gates, p.val ∈ g.inputs)
    (rejects : ∃ y, circuitFun n C (pull source y) = false) :
    ∃ D : Circuit, Monotone2 D ∧ circuitFun m D = (fun y => circuitFun n C (pull source y)) ∧
      D.size < C.size := by
  let start : List Stat × List Gate := (List.ofFn (code source),[])
  let finish := elim m C.gates start
  have seed (y : Fin m → Bool) : Inv m (List.ofFn y) (List.ofFn (pull source y)) start := by
    refine ⟨by simp [start],?_⟩
    intro i
    by_cases inside : i < n
    · let t : Fin n := ⟨i,inside⟩
      change ((List.ofFn (code source)).getD t.val _).Valid (m+0) ∧
        ((List.ofFn (code source)).getD t.val _).val (List.ofFn y) = (List.ofFn (pull source y)).getD t.val _
      rw [getD_ofFn',getD_ofFn']
      cases h : source t with
      | none => simp [code,h,pull,Stat.Valid,Stat.val]
      | some u => simp [code,h,pull,Stat.Valid,Stat.val,u.isLt]
    · have a : start.1.getD i (Sum.inl false) = Sum.inl false :=
        List.getD_eq_default _ _ (by simp [start]; omega)
      have b : (List.ofFn (pull source y)).getD i false = false :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [a,b]; exact ⟨trivial,rfl⟩
  have known : start.1.getD p.val (Sum.inl false) = Sum.inl false := by
    change (List.ofFn (code source)).getD p.val _ = _
    rw [getD_ofFn']; simp [code,removed]
  have limit := elim_count m p.val C.gates start mono (by simp [start]) ⟨false,known⟩
  have cost : finish.2.length + C.gates.countP (fun g => decide (p.val ∈ g.inputs)) ≤ C.size := by
    simpa [start,finish,Circuit.size] using limit
  obtain ⟨g,hg,read⟩ := reader
  have charge : 0 < C.gates.countP (fun h => decide (p.val ∈ h.inputs)) := by
    by_contra! zero
    exact (List.countP_eq_zero.mp (Nat.le_zero.mp zero) g hg) (decide_eq_true read)
  have short : finish.2.length < C.size := by omega
  let out := finish.1.getD C.output (Sum.inl false)
  have eval (y : Fin m → Bool) :
      out.val (wiresFrom finish.2 (List.ofFn y)) = circuitFun n C (pull source y) :=
    ((inv_elim m (List.ofFn y) (by simp) C.gates _ start mono (seed y)).2 C.output).2
  have legal : ∀ h ∈ finish.2, Ok h := elim_ok m C.gates start (by simp [start])
  cases result : out with
  | inr i =>
    refine ⟨⟨finish.2,i⟩,legal,?_,short⟩
    funext y
    have h := eval y
    rw [result] at h
    exact h
  | inl b =>
    have const (y : Fin m → Bool) : b = circuitFun n C (pull source y) := by
      have h := eval y
      rw [result] at h
      exact h
    obtain ⟨y,hy⟩ := rejects
    have off : b = false := (const y).trans hy
    refine ⟨⟨[],m⟩,by intro h mem; simp at mem,?_,by change 0 < C.size; omega⟩
    funext z
    change (List.ofFn z).getD m false = _
    rw [List.getD_eq_default _ _ (by simp)]
    exact off.symm.trans (const z)

theorem read_of_separation {n : ℕ} (C : Circuit) (mono : Monotone2 C) (p : Fin n)
    (out : C.output ≠ p.val) (x y : Fin n → Bool)
    (ordered : ∀ t, t ≠ p → x t = true → y t = true)
    (on : circuitFun n C x = true) (off : circuitFun n C y = false) :
    ∃ g ∈ C.gates, p.val ∈ g.inputs := by
  by_contra! unread
  have wires (w : ℕ) : w ≠ p.val → val C (List.ofFn x) w = true → val C (List.ofFn y) w = true := by
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      intro ne
      by_cases raw : w < n
      · let t : Fin n := ⟨w,raw⟩
        rw [val_input List.length_ofFn raw,val_input List.length_ofFn raw]
        simpa [t,raw] using ordered t (fun eq => ne (congrArg Fin.val eq))
      by_cases past : n+C.gates.length ≤ w
      · rw [val_ge List.length_ofFn past]; simp
      obtain ⟨k,rfl⟩ : ∃ k, w=n+k := ⟨w-n,by omega⟩
      have valid : k < C.gates.length := by omega
      rw [val_gate List.length_ofFn valid,val_gate List.length_ofFn valid]
      apply opMono_imp _ (mono_ops mono k valid)
      intro i hi
      by_cases earlier : i < n+k
      · simp only [earlier,ite_true]
        exact ih i earlier (fun eq => unread _ (gateAt_mem valid) (eq ▸ hi))
      · simp [earlier]
  have contradiction := wires C.output out on
  change circuitFun n C y = true at contradiction
  simp [off] at contradiction
end PEqualNP.Outside.L_meta_54113_not_aux.Transfer.DeleteInput

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace PEqualNP.Outside.L_meta_54113_not_aux.Transfer

def mask {n m : ℕ} (t : ℕ) (u : Fin n) (v : Fin m) : Bool :=
  t.testBit (m * u.val + v.val)

def cell {n m : ℕ} (u : Fin n) (v : Fin m) (w : Fin (n + m)) : Bool :=
  (oneEach u v).getD w.val false

theorem cell_toList {n m : ℕ} (u : Fin n) (v : Fin m) :
    List.ofFn (cell u v) = oneEach u v := by
  apply List.ext_getElem
  · simp [oneEach]
  · intro i hi hj
    simp [cell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

def dropWire {n m : ℕ} (p : ℕ) (i : Fin n) : Option (Fin m) :=
  let j := if i.val < p then i.val else i.val - 1
  if i.val = p then none else if h : j < m then some ⟨j, h⟩ else none

theorem smaller {n m n' m' : ℕ} (t t' : ℕ)
    (row : Fin n' → Fin n) (col : Fin m' → Fin m) (p : Fin (n + m))
    (a b c : Fin n × Fin m)
    (cert : mask t a.1 a.2 = true ∧ mask t b.1 b.2 = false ∧
      mask t c.1 c.2 = true ∧ cell c.1 c.2 p = false ∧
      (∀ i, i ≠ p → cell a.1 a.2 i = true → cell b.1 b.2 i = true) ∧
      (∀ u v, List.ofFn (DeleteInput.pull (dropWire (n := n+m) (m := n'+m') p.val) (cell u v)) =
        oneEach (row u) (col v)) ∧
      (∀ u v, mask t (row u) (col v) = mask t' u v) ∧
      (∃ (u : Fin n') (v : Fin m'), mask t' u v = false)) {k : ℕ} :
    RepSizeAtMost (@mask n m t) (k + 1) → RepSizeAtMost (@mask n' m' t') k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨ha, hb, hc, cp, ordered, embed, table, u0, v0, off⟩ := cert
  have evalCell (u : Fin n) (v : Fin m) : circuitFun (n+m) C (cell u v) = mask t u v := by
    change C.eval (List.ofFn _) = _
    rw [cell_toList]
    exact hr u v
  have out : C.output ≠ p.val := by
    intro eq
    have h := (hr c.1 c.2).trans hc
    change WireEval.val C (oneEach c.1 c.2) C.output = true at h
    rw [eq, WireEval.val_input (n := n+m) (by simp [oneEach]) p.isLt] at h
    exact Bool.noConfusion (cp.symm.trans h)
  have reads := DeleteInput.read_of_separation C hm p out (cell a.1 a.2) (cell b.1 b.2)
    ordered ((evalCell _ _).trans ha) ((evalCell _ _).trans hb)
  let src := dropWire (n := n+m) (m := n'+m') p.val
  have compute (u : Fin n') (v : Fin m') :
      circuitFun (n+m) C (DeleteInput.pull src (cell u v)) = mask t' u v := by
    change C.eval (List.ofFn (DeleteInput.pull _ _)) = _
    rw [embed u v]
    exact (hr _ _).trans (table u v)
  obtain ⟨D, legal, eqv, size⟩ := DeleteInput.deleteInput C hm src p
    (by simp [src, dropWire]) reads ⟨cell u0 v0, (compute u0 v0).trans off⟩
  refine ⟨D, legal, by omega, ?_⟩
  intro u v
  rw [← cell_toList u v]
  change circuitFun (n'+m') D (cell u v) = _
  rw [eqv]
  exact compute u v

end PEqualNP.Outside.L_meta_54113_not_aux.Transfer

namespace PEqualNP.Outside.L_meta_54113_not_aux.Final

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.L_meta_54113_not_aux.Transfer

theorem smallerReordered {n m n' m' : ℕ} (t t' : ℕ)
    (row : Fin n' → Fin n) (col : Fin m' → Fin m) (p : Fin (n + m))
    (src : Fin (n+m) → Option (Fin (n'+m'))) (removed : src p = none)
    (a b c : Fin n × Fin m)
    (cert : mask t a.1 a.2 = true ∧ mask t b.1 b.2 = false ∧
      mask t c.1 c.2 = true ∧ cell c.1 c.2 p = false ∧
      (∀ i, i ≠ p → cell a.1 a.2 i = true → cell b.1 b.2 i = true) ∧
      (∀ u v, List.ofFn (DeleteInput.pull src (cell u v)) =
        oneEach (row u) (col v)) ∧
      (∀ u v, mask t (row u) (col v) = mask t' u v) ∧
      (∃ (u : Fin n') (v : Fin m'), mask t' u v = false)) {k : ℕ} :
    RepSizeAtMost (@mask n m t) (k + 1) → RepSizeAtMost (@mask n' m' t') k := by
  rintro ⟨C, hm, hs, hr⟩
  obtain ⟨ha, hb, hc, cp, ordered, embed, table, u0, v0, off⟩ := cert
  have evalCell (u : Fin n) (v : Fin m) : circuitFun (n+m) C (cell u v) = mask t u v := by
    change C.eval (List.ofFn _) = _
    rw [cell_toList]
    exact hr u v
  have out : C.output ≠ p.val := by
    intro eq
    have h := (hr c.1 c.2).trans hc
    change WireEval.val C (oneEach c.1 c.2) C.output = true at h
    rw [eq, WireEval.val_input (n := n+m) (by simp [oneEach]) p.isLt] at h
    exact Bool.noConfusion (cp.symm.trans h)
  have reads := DeleteInput.read_of_separation C hm p out (cell a.1 a.2) (cell b.1 b.2)
    ordered ((evalCell _ _).trans ha) ((evalCell _ _).trans hb)
  have compute (u : Fin n') (v : Fin m') :
      circuitFun (n+m) C (DeleteInput.pull src (cell u v)) = mask t' u v := by
    change C.eval (List.ofFn (DeleteInput.pull _ _)) = _
    rw [embed u v]
    exact (hr _ _).trans (table u v)
  obtain ⟨D, legal, eqv, size⟩ := DeleteInput.deleteInput C hm src p
    removed reads ⟨cell u0 v0, (compute u0 v0).trans off⟩
  refine ⟨D, legal, by omega, ?_⟩
  intro u v
  rw [← cell_toList u v]
  change circuitFun (n'+m') D (cell u v) = _
  rw [eqv]
  exact compute u v

theorem dropFive : RepSizeAtMost (@mask 4 6 1897457) 9 → RepSizeAtMost (@mask 4 5 245233) 8 := by
  exact smaller 1897457 245233 (id : Fin 4 → Fin 4) (Fin.castSucc : Fin 5 → Fin 6)
    9 (0,5) (0,1) (1,0) (by decide +kernel)

def rows (u : Fin 4) : Fin 4 :=
  ([2,1,3,0] : List (Fin 4)).getD u.val 0

def cols (v : Fin 4) : Fin 5 :=
  ([4,2,1,3] : List (Fin 5)).getD v.val 0

def source (i : Fin 9) : Option (Fin 8) :=
  ([some 3, some 1, some 0, some 2, none, some 6, some 5, some 7, some 4] :
    List (Option (Fin 8))).getD i.val none

theorem dropZero : RepSizeAtMost (@mask 4 5 245233) 8 → RepSizeAtMost (@mask 4 4 5870) 7 := by
  exact smallerReordered 245233 5870 rows cols 4 source (by decide +kernel)
    (0,0) (0,1) (1,1) (by decide +kernel)

theorem noNine : ¬ RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) =>
    (1897457 : ℕ).testBit (6 * u.val + v.val)) 9 := by
  intro h
  exact PEqualNP.Outside.L_meta_54113_not_aux.Core.lower (dropZero (dropFive h))

end PEqualNP.Outside.L_meta_54113_not_aux.Final

theorem PEqualNP.Outside.L_meta_54113_not : ¬ (PEqualNP.Represents.RepSizeAtMost (fun (u : Fin 4) (v : Fin 6) => (1897457 : ℕ).testBit (6 * u.val + v.val)) 9) :=
  PEqualNP.Outside.L_meta_54113_not_aux.Final.noNine
