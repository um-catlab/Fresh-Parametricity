# Why does PL equality survive an FPL client?

Two implementations hide different types. PL proves them equal. An FPL client can create a fresh case, seal a value, and try to recover it. What prevents that client from distinguishing the implementations?

## 1. Run a seal and an opening

PL separates **values** $v$ from **computations** $M$. Write $X$ for a value-type variable and $Q$ for a computation-type variable.

$$
\begin{aligned}
 A &::= X\mid\mathsf{Bool}\mid A\times A\mid U B\\
 B &::= Q\mid\mathsf{Obs}\mid A\to B\mid\forall X.B\mid\forall Q.B
\end{aligned}
$$

A value of type $U B$ is a thunk. Forcing $\mathsf{thunk}(M)$ runs $M$. A computation of type $\mathsf{Obs}$ can halt with either Boolean, raise error, or diverge. Both languages have general recursion. The derived return type and its introduction form are

$$
F A=\forall Q.\,U(A\to Q)\to Q,\qquad
\mathsf{ret}_A(v)=\Lambda Q.\lambda k.\,(\mathsf{force}\ k)\,v.
$$

<details><summary>Term syntax and notation</summary>

| Syntactic class | PL forms in named notation |
|---|---|
| Value | Variable, true, false, pair $(v,w)$, thunk $\mathsf{thunk}(M)$. |
| Computation | $\mathsf{force}\,v$, $\lambda x:A.M$, $M\,v$, $\Lambda X.M$, $M[A]$, $\Lambda Q.M$, $M[B]$, Boolean elimination, product elimination, $\mathsf{halt}\,v$, $\mathsf{error}$, and $\mathsf{fix}_B\,x.M$. |

Boolean elimination chooses a branch on true or false. Product elimination substitutes the two components into its body. $\mathsf{fix}_B\,x.M$ unfolds to $M[\mathsf{thunk}(\mathsf{fix}_B\,x.M)/x]$. Type application substitutes a type for the bound variable. In FPL a runtime name $i$ and a sealed value are values, while allocation and opening are computations. Typing judgments use separate value and computation sorts. We suppress the empty initial heap in interface typings.

</details>

**FPL** adds the value types $\mathsf{Case}\,A$ and $\mathsf{OSum}$. A case is a fresh name for sealing and opening values of a given type. Every sealed value has the common type $\mathsf{OSum}$.

| Term | Typing |
|---|---|
| $\mathsf{new}_A\,k.M$ | If $M:B$ with $k:\mathsf{Case}\,A$, the allocation has type $B$. |
| $\mathsf{seal}_k(v)$ | If $k:\mathsf{Case}\,A$ and $v:A$, the seal has type $\mathsf{OSum}$. |
| $\mathsf{open}_k(p;\,x.M;\,N)$ | If $k:\mathsf{Case}\,A$, $p:\mathsf{OSum}$, $M:B$ with $x:A$, and $N:B$, the opening has type $B$. |

The heap $\Sigma$ lists payload types in allocation order. Fresh allocation appends $A$ and replaces $k$ by the name $|\Sigma|$. Write $M[v/x]$ for capture-avoiding substitution. At a fixed heap the two opening rules are

$$
\mathsf{open}_i(\mathsf{seal}_j(v);\,x.M;\,N)\longrightarrow
\begin{cases}M[v/x]&i=j,\\N&i\ne j.\end{cases}
$$

**Work it out.** Take $b=\mathsf{false}$. What are the final computation and heap? What changes if the client opens with a second freshly allocated Boolean case?

~~~text
P_b = new_Bool k. open_k(seal_k(b); x. halt x; error)
~~~

<details><summary>Show the two reductions</summary>

Starting at the empty heap, allocation gives name 0 and heap $[\mathsf{Bool}]$. The successful opening gives $\mathsf{halt}\,\mathsf{false}$. With a second allocation the heap is $[\mathsf{Bool},\mathsf{Bool}]$ and the opener compares 1 with 0. It takes the failure branch and raises error. The payload type agrees in both runs.

</details>

[Term grammar](../FP.sig) · [Typing](../Typing.v) · [Reduction rules](../OpSem.v)

## 2. Read both sides of the theorem

**Source judgment.** $\Gamma$ assigns value types to free term variables. In $\Gamma;\Delta;\Phi\Vdash\varphi$, $\Delta$ lists logical variables and $\Phi$ lists assumed formulas. For $\Gamma\vdash_{\rm PL}M,N:B$, the hypothesis is a derivation with $\Delta=\Phi=[]$ of

$$
\mathsf{PEqC}(B,M,N)
\;:=\; \mathsf{thunk}(M)=_{U B}\mathsf{thunk}(N).
$$

**Identity extension** is the PL rule identifying equality at a type with its relational interpretation when each free type variable is related by equality. At a value universal the relational clause says

$$
 f\mathrel{\mathcal R_{\forall X.B}}g
 \iff \forall A,A',R.\quad f[A]\mathrel{\mathcal R_{B[X\mapsto(A,A',R)]}}g[A'] .
$$

Here $R$ ranges over relations between values of $A$ and $A'$. Products relate components, thunks relate suspended computations, and functions send related inputs to related outputs. At a computation universal the relation on thunks must also relate error to error and be admissible for recursion. We will instantiate the value-universal clause on two different representations in §9.

**Target judgment.** Write $P\Downarrow o$ if a finite native run from $([],P)$ reaches $\mathsf{halt}\,\mathsf{true}$, $\mathsf{halt}\,\mathsf{false}$, or $\mathsf{error}$, as specified by $o$. Its final heap may be arbitrary. An **FPL closing context** $C$ at $(\Gamma,B)$ is a well-typed FPL program with one computation hole. Plugging in $\Gamma\vdash M:B$ gives a closed computation $C[M]:\mathsf{Obs}$. Binders around the hole can supply its free variables.

For typed endpoints, contextual equivalence is

$$
 \Gamma\vdash_{\rm FPL} M\cong N:B
 \iff \forall C \text{ closing at }(\Gamma,B),\ \forall o.\quad
 C[M]\Downarrow o\iff C[N]\Downarrow o .
$$

The finite observations include both Booleans and error. For closed, well-typed programs, progress and determinism give agreement on divergence too.

**Check.** May $C$ use an FPL opening when $M$ is literally PL syntax? **Yes.** PL programs are also well-typed FPL programs. For a hole of type $\mathsf{Bool}\to\mathsf{Obs}$ with empty term context, the following FPL context typechecks.

~~~text
C[–] = (λf:U(Bool → Obs). new_Bool k.
          open_k(seal_k(true); x. (force f) x; error))
       (thunk [–])
~~~

The hole receives the function. The surrounding FPL code supplies the seal and the opening. [PL judgments and identity extension](../PLLogic.v) · [Native contexts and hole typing](../CtxEquiv.v) · [Finite observations](Nominal/Replay.v)

## 3. Where does freshness enter?

Write $\widehat A,\widehat B,\widehat M$ for the fresh translation. It commutes with the ordinary constructors except at a **value-type** universal.

$$
\begin{aligned}
 \widehat{\forall X.B}&=\forall X.\,\mathsf{Case}\,X\to\widehat B\\
 \widehat{\Lambda X.M}&=\Lambda X.\lambda k:\mathsf{Case}\,X.\widehat M\\
 \widehat{M[A]}&=\mathsf{new}_{\widehat A}\,k.\,(\widehat M[\widehat A])\,k .
\end{aligned}
$$

The new argument $k$ is unused by a translated abstraction. An FPL inhabitant of the translated type may inspect it. The **wrapper** $W_B$ acts on FPL computations at $\widehat B$. Its value-universal clause is

$$
 W_{\forall X.B}(e)=
 \Lambda X.\lambda s:\mathsf{Case}\,X.\,
 W_B\big(\mathsf{new}_X\,t.\,(e[X])\,t\big).
$$

The client supplies $s$. The internal call receives $t$. For an open term write $W_{\Gamma,B}$ for wrapping the result and each free term variable.

<details><summary>All wrapper clauses and the open wrapper</summary>

$V_A(v;k)$ passes a wrapped value to the computation body $k$. Write $k(v)$ for substituting $v$ into that body. This convention lets a product wrapper unpack its argument.

$$
\begin{aligned}
 V_X(v;k)&=V_{\mathsf{Bool}}(v;k)=k(v)\\
 V_{U B}(v;k)&=k(\mathsf{thunk}(W_B(\mathsf{force}\ v)))\\
 V_{A\times D}(v;k)&=\mathsf{split}\ v\ \mathsf{as}\ (x,y)\ \mathsf{in}\\
 &\qquad V_A(x;\,a\mapsto V_D(y;\,d\mapsto k((a,d))))\\
 W_Q(e)&=W_{\mathsf{Obs}}(e)=e\\
 W_{A\to B}(e)&=\lambda x:\widehat A.\,V_A(x;\,a\mapsto W_B(e\,a))\\
 W_{\forall Q.B}(e)&=\Lambda Q.\,W_B(e[Q]).
\end{aligned}
$$

Use the value-universal clause above for $W_{\forall X.B}$. For environment entries $x_i:A_i$ in Rocq list order, set $H_0=W_B(e)$ and $H_{i+1}=V_{A_i}(x_i;\,a\mapsto H_i[a/x_i])$. Then $W_{\Gamma,B}(e)=H_{|\Gamma|}$. All displayed binders are fresh for their surrounding terms.

</details>

**Theorem to explain.** Let $D$ be a PL derivation of $\mathsf{PEqC}(B,M,N)$ under $\Gamma$ and empty logical assumptions. Assume the two PL typings and that $\Gamma,B$ use PL types. Put $M^w=W_{\Gamma,B}(\widehat M)$ and likewise for $N^w$. Then

$$
 \widehat\Gamma\vdash_{\rm FPL} M^w\cong N^w:\widehat B .
$$

**Why include $W$?** Let $T=\forall X.\mathsf{Obs}$. At $U T\to T$, PL proves $\lambda f:U T.\mathsf{force}\,f$ equal to $\lambda f:U T.\Lambda X.(\mathsf{force}\,f)[X]$ by universal $\eta$. A client can give the bare translations a probe that compares its case argument with the client's own Boolean case. The first program forwards the client's case. The second allocates a fresh one. The checked observations are true and false. [Translation and wrapper](../Translate.v) · [Checked probe](Tests/XiAudit.v) · [Exact theorem](Roadmap.v)

## 4. What would suffice to prove it?

First work at the **literal interface** $(\Gamma,B)$. Here $M$ means the original PL syntax included in FPL. Reserve $\widehat M$ for the translated syntax at $(\widehat\Gamma,\widehat B)$. We will return to that interface in §8.

Fix a finite bitstring $s$. The proof constructs one evaluator for interpreting FPL programs in a model of PL. Write $T_s(P,o)$ if that evaluator runs the interpretation of $P$ on $s$ and obtains $o$. Write $\mathsf{Allowed}(s)$ if $s$ encodes a legal finite sequence of the commands defined in §5. We need exactly two facts.

| Fact | Quantifiers |
|---|---|
| **Ground characterization** | For every closed FPL $P:\mathsf{Obs}$ and every $o$, $P\Downarrow o\iff\exists s.\ \mathsf{Allowed}(s)\land T_s(P,o)$. |
| **Fixed-test agreement** | For a PL derivation $D$ as above and any FPL closing context $C$ at $(\Gamma,B)$, $\forall s,o.\ T_s(C[M],o)\iff T_s(C[N],o)$. |

**Try the proof before building the evaluator.** Suppose $C[M]\Downarrow\mathsf{true}$. Which fact gives you $s$? When you switch to $N$, which quantifier lets you keep it?

<details><summary>Show the three inferences</summary>

Use ground characterization forwards on $C[M]$ to choose $s$. Instantiate fixed-test agreement at that $s$ and true. The same $s$ still satisfies $\mathsf{Allowed}(s)$, so ground characterization backwards on $C[N]$ yields $C[N]\Downarrow\mathsf{true}$. Now exchange $M,N$.

</details>

PL adequacy for ordinary PL contexts alone does not give fixed-test agreement for $C$. The next sections construct the test, establish both directions of its native characterization, and show why this model validates the source derivation. [Proof assembled in Rocq](Abstraction/Conservativity/Link.v.in)

## 5. Build a test that can open a seal

Think of the native redex $\mathsf{open}_i(\mathsf{seal}_i(v);x.M;N)$ as two pieces meeting. The *sender* has $v:X$. The *receiver* knows what to do with any $x:X$, including how to continue after $M$. The model has to deliver $v$ to that receiver. How could a polymorphic program do this while treating $X$ abstractly?

### Interpret a case as two typed methods

Let $G$ be a type of guards. A guard represents one physical label and can check it against incoming bits before continuing. Define

$$
\begin{aligned}
G &= U(\forall Q.\, UQ\to Q),\\
\mathsf{Opt}(X)&=\forall Q.\,U(X\to Q)\to UQ\to Q,\\
\mathsf{Dict}(X)&=U(X\to F G)\ \times\ U(G\to\mathsf{Opt}(X)),\\
\mathsf{Alloc}&=U(\forall X.\,F(\mathsf{Dict}(X))).
\end{aligned}
$$

$\mathsf{Opt}(X)$ takes a success continuation and a failure thunk. A dictionary consists of an encoder and a decoder. Their shared private parameter is $X$. A generator at $\mathsf{Alloc}$ passes the two methods to the client within the same instantiation of $X$.

Write $\bar A$ for the type used by the **model interpretation**. Its special clauses are $\overline{\mathsf{Case}\,A}=\mathsf{Dict}(\bar A)$ and $\overline{\mathsf{OSum}}=U(F G)$. It commutes with every PL type former, including the universals. The hat $\widehat A$ from §3 denotes the fresh translation exposed to the actual FPL client.

Write $\mathsf{emit}(P)$ for the interpreting computation, called a *realizer*. These are its three fresh constructs in typed pseudocode. Calling a thunked method implicitly forces it. Binding $u:F A$ to $x.N$ runs $u$ with continuation $\mathsf{thunk}(\lambda x.N)$ at the required answer type.

~~~text
new_A k.P              run alloc at Ā, then bind the dictionary to k in emit(P)
seal_k(v)              thunk (encoder(k)(emit(v)))
open_k(p; x.M; N)      run the suspended encoder in emit(p), obtaining g:G
                       run decoder(k)(g) with x ↦ emit(M) and the failure thunk for emit(N)
~~~

Sealing builds a value, so the encoder is suspended until an opening. Ordinary term constructors follow the corresponding evaluator constructs. Type abstractions and type applications erase. On a PL term this is exactly its usual erasure. [Emission](Operational/OneHit/Emission.v.in) · [Dictionary types](Logic/Pull/CompilerParameters.v.in) · [Generator and semantic typing](Logic/Pull/Twin.v.in)

### Let the reader choose the bits, and let the program supply the payload

The evaluator adds two operations. **Capture** saves the current continuation as a typed escape. Invoking it later discards the current stack and runs a supplied thunk under the saved stack. **Choice** reads a bit and runs the selected branch. Exhausted input selects the left branch. The allocator itself is a PL term typed with these two operations as free variables. Substituting their realizers gives a semantically typed allocator. The input bits and captured stacks belong to this model.

A **scripted observation** is the resulting finite evaluation judgment

$$
 T_s(P,o)\ \equiv\ \mathsf{emit}(P)\Downarrow_s\mathsf{code}(o).
$$

Here $\Downarrow_s$ means finitely many evaluator steps with initial bitstring $s$. The code of a native observation is the corresponding realizer halt or error. A binary choice consumes a bit when available. A continuation jump keeps whatever input remains.

<details><summary>The model of PL, its relations, and the types of the two operations</summary>

**Realizers and observations.** A realizer is a value or computation of the auxiliary, type-erased evaluator. A stack $k=[v_1,\ldots,v_n]$ is a list of value arguments. Write $k[m]=m\,v_1\cdots v_n$. Write $m\Downarrow_s o$ when the evaluator reaches $o$ in finitely many steps on bitstring $s$. The possible observations are $\mathsf{halt}(\mathsf{true})$, $\mathsf{halt}(\mathsf{false})$, and $\mathsf{error}$. Define $m\sim n$ by agreement on **every** bitstring and observation. [Scripted evaluator](Operational/Scripted/scripted.patch)

**Tests and semantic types.** For a binary relation $S$ on computation realizers, define
$$
\begin{aligned}
(k,l)\in S^\perp
 &\iff \forall (m,n)\in S.\ k[m]\sim l[n],\\
(m,n)\in S^{\perp\perp}
 &\iff \forall(k,l)\in S^\perp.\ k[m]\sim l[n].
\end{aligned}
$$
A partial equivalence relation (PER) $P$ is symmetric and transitive. Its domain is $\{x\mid P(x,x)\}$. A value type denotes a PER on value realizers. A computation type denotes a PER $P$ on computation realizers satisfying $P^{\perp\perp}\subseteq P$. [PERs](../Model.v) · [Test closure](../TT.v)

**Type variables and admissibility.** A relational environment assigns each free type variable two PERs $P,Q$ of its sort and a relation $R$. Well-formedness requires that replacing either argument of $R$ by a $P$-equal or $Q$-equal argument preserves membership. For a computation variable also require the following closure. For $x\in\mathrm{dom}(P)$ and $y\in\mathrm{dom}(Q)$, infer $R(x,y)$ whenever $k[x]\sim l[y]$ for all $(k,l)\in R^\perp$ satisfying $(k,k)\in P^\perp$ and $(l,l)\in Q^\perp$. PL's $\mathsf{Adm}$ denotes this closure applied to the logical predicate on thunks restricted to the two domains. It licenses fixpoint induction. [Environments](../Model.v) · [Predicate interpretation](../LogicModel.v)

**Two semantic operations.** Let $B,Q$ range over computation types and put $E_B=U(\forall Q.\,U B\to Q)$. The allocator uses
$$
\begin{aligned}
\mathsf{capture}&:U(\forall B.\, U(E_B\to B)\to B),\\
\mathsf{choose}&:U(\forall B.\, U B\to U B\to B).
\end{aligned}
$$
Capture gives its client an escape. Invoking the escape forces its argument thunk under the captured stack. Choice consumes the next bit and forces the selected thunk. An empty script selects the left branch. Both operations inhabit their semantic types. [Control](Operational/Control/Countermodel.v.in) · [Choice](Operational/Scripted/Scripted.v.in)

**Soundness.** Every PL derivation holds under assignments satisfying its assumptions. At a PL equation this gives equality in the interpreting PER. The fundamental theorem for typed terms and stability under PER equality then give related emissions under related substitutions. At $\mathsf{Obs}$ the empty stack yields agreement on each fixed script. [Soundness](../Soundness.v) · [Application to the two programs](Abstraction/Conservativity/Link.v.in)

</details>

### A legal word

A **word** $w$ is a finite list of commands. A physical label $p=(i,\ell)$ consists of a logical name $i$ and a copy number $\ell$. The former is the original heap index. The latter distinguishes different visits to its allocation. The code uses a pairing of naturals.

The public state consists of a point $(h,n)$ and a registry. The **tick** $h$ counts completed native openings, successes and failures together. The **supply** $n$ is the current native heap length. Each registered label has a birth point and a mark, either idle, waiting at a point, or carrying at a point. The registry persists across revisits. Initially the point is $(0,0)$ and the registry is empty.

| Command | Public check and update | What the typed methods do |
|---|---|---|
| $\mathsf{create}(p)$ | At $(h,n)$, register a new copy of logical name $n$ as idle. Move to $(h,n+1)$. | Supply the new dictionary to the allocation body. |
| $\mathsf{miss}(s,r)$ | Sender $s$ and receiver $r$ have different logical names. Advance the tick. | Run the failure branch. |
| $\mathsf{pull}(s,r,p)$ | $r$ is registered. Register a new copy $p$ of $r$ marked waiting at the current point. Reenter just after its birth. | Save the receiver's success continuation and stack. Revisit the allocation with that continuation available. |
| $\mathsf{push}(s,p)$ | $s$ is registered. Register a new copy $p$ of $s$ marked carrying at the current point. Reenter just after its birth. | Save the sender's payload. Revisit the allocation with that payload available. |
| $\mathsf{take}(s)$ | $s$ is marked waiting at a point $u$ with the current tick. Advance from $u$. | The present sender supplies its payload to the saved receiver. |
| $\mathsf{deliver}(s,r)$ | $r$ is marked carrying at a point with the current tick. Advance from the current point. | Supply the saved payload to the present receiver. |

A new copy always has serial number equal to the current registry length. Reentry at a birth point $(h_b,n_b)$ restores $(h_b,n_b+1)$. Advancing from $(h,n)$ gives $(h+1,n)$. Methods check the physical labels they actually receive. The public checks above constrain the word independently of any program.

**Definition.** $\mathsf{Cert}(w)$ means these public transitions can consume $w$ from the initial state. Any final public state is allowed. $\mathsf{encode}(w)$ concatenates the bit encodings of its commands. Thus

$$
\mathsf{Allowed}(s)\iff\exists w.\ \mathsf{Cert}(w)\land\mathsf{encode}(w)=s.
$$

<details><summary>The bit encoding</summary>

Write $u(p)=1^p0$ using the paired natural for $p$. Set $S(s)=101\,u(s)$ and $D(s,r)=S(s)\,0\,110\,u(r)\,u(s)$. Concatenation is juxtaposition. In table order, the six encodings are $100\,u(p)$, $D(s,r)\,0$, $D(s,r)\,11\,u(p)$, $S(s)\,11\,u(p)$, $S(s)\,10$, and $D(s,r)\,10$. A command begins with 1. Empty input therefore cannot start a command.

</details>

[Exact command rules and encoding](Abstraction/Conservativity/TwinCommands.v) · [Guard parser](Logic/Pull/Protocol.v.in)

### Run the same word twice

Return to $P_b$ from §1. Put $p=(0,0)$ and $q=(0,1)$. Predict both answers on the word below before changing the payload.

~~~text
create(p)       Allocate a Boolean case. Both methods initially have label p.
pull(p,p,q)     At the opening, save x ↦ halt x. Reenter the allocation with copy q.
take(q)         The encoder for q receives b and sends it to the saved continuation.
~~~

<!-- seal-demo -->

The native run opens once. In the test, the second visit supplies $b$ to the waiting continuation at the same native inspection. $\mathsf{Cert}(w)$ is identical for both Booleans. $\mathsf{halt}\,b$ gets its argument from the program. [Checked fixed word and both answers](Abstraction/Conservativity/SealTest.v.in)

## 6. Why some word covers every finite native run

The example gave us a word by inspection. Now fix an **arbitrary** closed, well-typed native run $P_0\to\cdots\to P_L$ ending in an observation. We must construct a finite word even when the payload contains functions, names, or another sealed value.

### Induct on the end of the prefix and track one occurrence

At position $n$, list the **occurrences** of runtime names in the program, including names inside thunks. Two occurrences of native name $i$ may have different physical copies. A valuation $f$ assigns each position $j$ a physical label. Writing $P_n[f]$ replaces the labels occurrence by occurrence. A valuation is **valid** if each live occurrence is assigned a registered copy with the correct logical name.

Each surviving output occurrence in a native step has an input predecessor, except when allocation introduces its name. Substitution can copy an occurrence to several places. For a given output place its predecessor is still determined. Write $x\leadsto_{a,b}j$ when following predecessors from $j$ at time $b$ reaches $x$ at time $a$.

An auxiliary machine state stores the registry with its saved allocation bodies and optional offers, the tick, native heap types, and $P_n[f]$. One **scheduled move** is either an ordinary internal reduction or one of the six interactions above, with its actual program redex and payload. A registry has **valid origins** if every entry points to a genuine allocation of its logical name along the fixed native run with a valid valuation at that allocation.

**Induction invariant** (Rocq name `advance`). For every $a\le b$, start with valid origins and a valid $f$ at $a$. Choose one occurrence $j$ at $b$. There is a finite sequence of scheduled moves from $P_a[f]$ to $P_b[g]$ with an extended registry, valid origins, and a valid $g$, such that

$$
 \forall x.\quad x\leadsto_{a,b}j\quad\Longrightarrow\quad g(j)=f(x).
$$

This equality is of *physical* labels. For the other occurrences we need only validity. The Rocq statement also permits a dummy index $j$ when the endpoint has no live occurrences. Then its ancestor condition is vacuous, but reaching the endpoint still has content.

**Why strengthen the induction?** At a match, both sides can denote the correct logical key while using different physical copies. To activate a stored continuation, the sender must reach the particular copy carrying that continuation. The clause $g(j)=f(x)$ gives exactly that control. Requiring it for every surviving occurrence simultaneously would give a different induction problem. [Occurrences of names](Logic/State/Occurrences.v) · [One-step predecessors](Logic/Pull/Charts.v) · [Invariant and proof](Logic/Pull/Routing.v)

### The successful opening, in detail

Suppose the last step, from $n$ to $n+1$, is

$$
 E[\mathsf{open}_i(\mathsf{seal}_i(v);\,x.M;\,N)]
 \longrightarrow E[M[v/x]] .
$$

$E$ is the **strict evaluation context** of the redex, built from the hole by applying a value, a value type, or a computation type. The receiver's continuation is $K(x)=E[M]$. A name occurrence in the answer $K(v)$ either came from $K$ or from a substituted copy of $v$. For example, in $\mathsf{halt}\,\mathsf{true}$ under an empty stack there are no names. In $\mathsf{open}_k(x;\,y.M';\,N')$ with $x$ replaced by $\mathsf{seal}_j(u)$, the displayed $k$ comes from $K$ and $j$ comes from $v$.

| Origin of the requested occurrence | Save on this visit | Obtain on the other visit | Finish |
|---|---|---|---|
| The continuation or its stack | $K$, using `pull` | The sender's $v'$ | `take` computes $K(v')$. |
| The payload | $v$, using `push` | The receiver's $K'$ | `deliver` computes $K'(v)$. |

The primes denote another valuation of the *same native inspection*. Here is why the other visit exists.

1. The physical key of the saved side is registered. Its entry supplies a genuine earlier allocation at some position $u$. At the native match, sender and receiver both denote the name born there.
2. Register a new copy $p$ with the saved offer. Reenter the birth body at $u+1$. Every occurrence introduced by that allocation now carries $p$. Already existing names retain valid copies.
3. Apply the induction hypothesis on the interval from $u+1$ to $n$, requesting the **opposite endpoint** of the opening. This application ends at $n$, strictly earlier than $n+1$. The scheduled execution may take many steps. The decreasing measure is the endpoint of the underlying native prefix.
4. That opposite endpoint denotes the allocated name. Tracing its occurrence back to $u+1$ must reach an occurrence introduced by this allocation. Earlier heap entries have strictly smaller indexes. The induction hypothesis therefore gives **physical label $p$** at the endpoint. The archived offer is still registered.
5. Both visits correspond to the same native tick at position $n$. Perform `take` or `deliver`. For every output occurrence, use the copy from its actual side of substitution. All now denote the correct native names. The chosen $j$ comes from the saved side, so it keeps precisely the physical copy demanded by the invariant.

**The other induction cases.** For an empty interval leave $f$ alone. For an ordinary step follow its predecessor map. At allocation keep old predecessors and give all fresh occurrences the new label. On failure, validity turns the native inequality into unequal logical labels, so `miss` takes the correct branch. To extend any prefix by one step, first request the predecessor of $j$ at $n$ using the induction hypothesis, then use the last-step construction. If $j$ is new there is no ancestor condition to propagate. These cases prove `Routing.cover`. [Hit construction](Logic/Pull/Routing.v) · [Native run supplies the occurrence data](Logic/State/NativeCharts.v)

**Nested check.** Let $k:\mathsf{Case}\,\mathsf{OSum}$ and $a:\mathsf{Case}\,\mathsf{Bool}$. Open $\mathsf{seal}_k(\mathsf{seal}_k(\mathsf{seal}_a(\mathsf{true})))$ twice with $k$. Where does the second sender's $k$ come from after the first opening?

<details><summary>Show the occurrence</summary>

The first result is $\mathsf{seal}_k(\mathsf{seal}_a(\mathsf{true}))$. Its tag $k$ was inside the first payload. The second receiver's $k$ can come from the continuation instead. Thus two occurrences of the same logical name demand different provenance. For the requested sender occurrence the proof saves the payload. The original single-receiver machine misses this very example. [Native example and impossibility result](Logic/Pull/SelfSeal.v)

</details>

Finally take $a=0$, with empty registry. A closed, well-typed FPL program at the empty heap has no runtime names. The endpoint is $\mathsf{halt}\,\mathsf{true}$, $\mathsf{halt}\,\mathsf{false}$, or error, so every valuation draws the same terminal program there. Coverage supplies a scheduled run ending at $o$. Read its **public word** by deleting silent moves and recording the command for each remaining move. Every projected move obeys the public rules, so the word is certified. It remains to show that the evaluator can actually run that word, and that every certified answer is genuine. [Native coverage](Logic/Pull/Completeness.v) · [From a schedule to a certified word](Abstraction/Conservativity/TwinCommands.v)

## 7. Why every certified model answer is native

**Relate one machine state to one evaluator term.** A ledger entry $(i,c,z)$ associates physical label $i$ with a machine cell $c$ and its implementing token $z$. The token contains its allocator's stack and client body, together with an empty slot, a saved success continuation and stack, or a saved payload. Write $R_g(i,v)$ when $v$ is the closed dictionary built from token $z$ for label $i$ in ledger $g$. Write $m\simeq_g p$ for the structural encoding relation on machine and evaluator terms. Its name case uses $R_g$. A ledger is *interpreted* if each token encodes its cell's allocation and saved data under $R_g$. Define
$$
\operatorname{related}(Z,p)\iff
\exists g.\ \operatorname{registry}(Z)=\operatorname{forgetTokens}(g)
\;\land\;g\text{ interpreted}\;\land\;
\operatorname{program}(Z)\simeq_g p.
$$
At the start the ledger is empty and $p=\operatorname{emit}(P)$. [Ledger](Logic/Pull/TwinWorld.v.in) · [Initial state](Logic/Pull/TwinSimulation.v.in)

**One step.** Suppose reachable state $Z$ takes dialogue step $d$ to $Z'$ and $\operatorname{related}(Z,p)$. There exists $p'$ related to $Z'$ such that, for every remaining word $w$ and observation $o$,
$$
p\Downarrow_{\operatorname{encode}(dw)}\mathsf{code}(o)
\iff p'\Downarrow_{\operatorname{encode}(w)}\mathsf{code}(o).
$$
Here $dw=w$ for a silent step. For a terminal machine state, its related term is exactly the evaluator's code for its observation. Induction **backwards along a given play** therefore realizes its outcome on the given certified word. With native coverage, this proves $P\Downarrow o$ implies existence of a successful test. [Step equivalence](Logic/Pull/TwinSimulation.v.in) · [Realization](Logic/Pull/TwinRealization.v.in)

**One step worked out.** Take a `take` at physical label $p$. In the ledger $p$ has a waiting cell. Its token therefore contains a stack $k$ representing the saved strict context and a success body $m$ representing the saved receiver. Let $v'$ realize the value $v$ supplied by the present sender. The emitted method invokes the saved escape, producing $k[m[v'/x]]$. The machine resumes the saved receiver with $v$. The encoding relation is preserved by substitution and by rebuilding the stack, so the two successors are related. A `deliver` exchanges the roles: the ledger supplies $v'$ and the current receiver supplies $k,m$. Both substitutions take place at the private type of the allocation that created the two methods. [Operational coupling](Logic/Pull/TwinSimulation.v.in) · [Method reductions](Logic/Pull/TwinPackets.v.in)

**Recover a play from a model answer.** Fix a certified word $w$ and a terminating model execution on its bits. Induct on $w$. First expose a boundary by following silent machine steps. Native progress applies after replacing physical labels by logical names. Each ordinary step either consumes a model reduction or leaves the model term unchanged and decreases the number of type applications in the machine term. The pair (remaining model steps, number of type applications) decreases lexicographically. Exposure ends at $o$, an allocation, or an inspection. [Exposure](Logic/Pull/Exposure.v.in)

At $o$, stop with whatever suffix remains. On the empty word an allocation or inspection cannot yield an answer, since its method requires a command prefix beginning with 1. On a nonempty word $dw$, the method reads the command prefix and checks its labels. Together with certification this identifies an actual dialogue step for $d$. The forward implication of the step equivalence gives an answer on $w$. Apply the induction hypothesis. [Recognition](Logic/Pull/TwinRecognition.v.in) · [Recovered play](Logic/Pull/TwinAdequacy.v.in)

**Erase the auxiliary play.** Coherence says that the current program, after erasing copy labels, is reachable from the original $P$ at the recorded inspection count. Every stored allocation and marked inspection also has such a history. From one deterministic native start, two prefixes ending *at an inspection* with the same inspection count have identical heaps and redexes. Ordinary reductions can run at the same tick, but the next inspection increments it immediately. Two different inspections on this deterministic run therefore cannot both be the next inspection at that tick. The saved entry identifies the logical key of its allocation. Reaching its matching method at that very inspection establishes a native hit. Replacing the present physical payload by the saved one (or conversely) gives the same erased payload, so taking the native success branch yields the erased successor. Coherence survives the join. At a terminal state it yields $P\Downarrow o$. This proves reflection for each certified word, including plays that stop early. [Inspection uniqueness](Logic/Pull/Machine.v) · [Coherence](Logic/Pull/Bidirectional.v)

## 8. Transport one witness, then change interface

Fix a PL derivation $\Gamma;\varnothing;\varnothing\Vdash \mathsf{thunk}\,M=_{U B}\mathsf{thunk}\,N$. Fix any **FPL** closing context $C$ with hole $\Gamma\vdash B$.

**Three lemmas.** Given related left and right substitutions, PL soundness relates $M$ and $N$ at the *left* substitution in its type's PER. The fundamental theorem of typing relates $N$ at the left substitution to $N$ at the right substitution. Closure of the heterogeneous relation under left PER equality joins these facts (`source_pair`). Induction on the typing of $C$ preserves the resulting relation through every constructor, including allocation and opening (`contexts`). Testing the two closed computations at $\mathsf{Obs}$ with the empty stack gives $T_s(C[M],o)\iff T_s(C[N],o)$ for **every** bitstring $s$ (`same_scripts`). [Source and context lemmas](Operational/OneHit/LiteralTransfer.v.in) · [Unrestricted instantiation](Logic/Pull/instantiate.py)

In symbols, let $\gamma,\delta$ be related closing substitutions and let $=_L$ be the left PER equality at $B$. Write $R_B$ for the binary interpretation of $B$ across the two environments. With $M_\gamma$ denoting the interpretation under $\gamma$, the composition is
$$
 M_\gamma =_L N_\gamma,\qquad N_\gamma\mathrel{R_B}N_\delta
 \quad\Longrightarrow\quad M_\gamma\mathrel{R_B}N_\delta .
$$
This extra endpoint matters for an open term: $C$ can bind variables on its way to the hole. For example, the allocation case of the context induction combines related allocation bodies with the related allocator. The opening case combines related dictionaries, scrutinees, success continuations, and failure thunks. The resulting comparison at the root has no free term variables. [Compatibility of the emitted operations](Operational/OneHit/TypedInterface.v.in)

**Finish the proof.** Read down, keeping $C,s,o$ fixed after choosing $s$.
$$
\begin{aligned}
 C[M]\Downarrow o
 &\Longrightarrow \exists s.\ \mathsf{Allowed}(s)\land T_s(C[M],o) &&\text{coverage and realization}\\
 &\Longrightarrow \exists s.\ \mathsf{Allowed}(s)\land T_s(C[N],o) &&\text{same script}\\
 &\Longrightarrow C[N]\Downarrow o &&\text{reflection}.
\end{aligned}
$$
Exchange the endpoints for the converse. Quantify over $C,o$ to obtain literal FPL contextual equivalence at $B$. [Witness transport](Abstraction/Conservativity/Link.v.in)

**Change the hole type.** An adapter carries the result from the old interface to the new one and the free variables back. At an arrow it adapts arguments backwards and results forwards. Call the translated interface *tagged* because its value universal takes an explicit case argument. At a value universal the adapter accepts and discards the caller's case when the destination is tagged, and supplies a fresh case when the callee is tagged. A client's hole can occur under binders. Hoisting abstracts the hole over its free term variables and the intervening type binders, then reapplies this closure inside the client. Plugging the hoisted context gives the same observations as testing the adapted term. Thus adaptation preserves open contextual equivalence. [Adapters](Bridge/Adapters.v) · [Hoisting](Bridge/OpenCharacterization.v)

Adapting a literal PL term outward is contextually equivalent to its wrapped translation. Adapting that wrapped translation back is contextually equivalent to the literal term. Outward adaptation proves the roadmap conclusion. Reentry proves the converse equivalence of the two contextual tests. The wrapped client is an arbitrary FPL context with hole $\operatorname{tr}(\Gamma)\vdash\operatorname{tr}(B)$. [Outward boundary](Bridge/OpenAdapters.v) · [Reentry](Bridge/Reentry.v) · [Final theorem](Abstraction/Conservativity/Transfer.v.in)

Write $A_{\rm out}$ and $A_{\rm in}$ for the outward and inward **open** adapters. Up to contextual equivalence at the indicated interface, the two boundary equations for PL programs are
$$
 A_{\rm out}(M)\cong M^w,\qquad A_{\rm in}(M^w)\cong M .
$$
Starting with literal $M\cong N$, apply congruence of $A_{\rm out}$ and the first equation twice. This gives $M^w\cong N^w$. Starting with wrapped equivalence, use $A_{\rm in}$ and the second equation twice. Each comparison quantifies over all FPL closing contexts at *its own* interface. No single syntactic $C$ is required to have both hole types. [Open characterization](Bridge/OpenCharacterization.v)

**Where the prelim's route diverges.** Its §5 would construct an FPL equality derivation. An intermediate lemma says that wrapping an oblivious target term preserves it. In the current predicate, a function into $\mathsf{Obs}$ can qualify even when it passes the same case twice to a supplied query. A query can distinguish this use from two fresh cases after wrapping. The observational proof above uses the boundary equations for translated PL programs and the finite-test theorem. [Checked counterexample](Oblivious.v)

**Exercise.** Where would the proof break if $\mathsf{Allowed}(s)$ depended on the program being tested?

<details><summary>Show the missing premise</summary>

At the middle implication. The same-script lemma would still transport the answer. To apply reflection to $C[N]$ one would also need a proof that its certificate accepts $s$.

</details>

## 9. Representation independence

**Problem.** Hide a state together with an operation that reads it. Can an FPL client distinguish these two wrapped packages?

**Definition.** Let $D(X)=X\times U(X\to\mathsf{Obs})$. The Church existential is a computation type. For a representation type $A$ and fields $d:D(A)$, define
$$
\begin{aligned}
E &= \exists X.\,D(X)
   \;\equiv\; \forall \underline Z.\,U(\forall X.\,D(X)\to\underline Z)\to\underline Z,\\
\mathsf{pack}(A,d)&=\Lambda\underline Z.\,\lambda k.\,(\mathsf{force}\,k)[A]\,d.
\end{aligned}
$$
A client chooses the answer type $\underline Z$ and supplies a thunk $k$ that accepts fields at every representation type.

| | Representation | Initial state | Read operation, under a thunk |
|---|---|---|---|
| $P$ | $\mathsf{Bool}$ | $\mathsf{true}$ | $\lambda x.\,\mathsf{halt}\,x$ |
| $Q$ | $\mathsf{Bool}\times\mathsf{Bool}$ | $(\mathsf{true},\mathsf{false})$ | $\lambda y.\,\mathsf{split}\;y\;\mathsf{as}\;(u,v)\;\mathsf{in}\;\mathsf{halt}\,u$ |

Write $d_P,d_Q$ for the pairs of initial state and thunked operation. Each package is $\mathsf{pack}$ applied to its representation and fields.

**Try.** Give a relation $R(x,y)$ on the two representations. Check the initial states and the two operations on *arbitrary* $R$-related inputs.

<details><summary>Show the representation invariant and PL derivation</summary>

Take $R(x,y)\equiv y=(x,\mathsf{false})$. The initial states satisfy $R$ by reflexivity. For $R(x,y)$, substitute $(x,\mathsf{false})$ for $y$. Force/thunk, function β and product β give $\mathsf{halt}\,x$ on each side. Hence the two field pairs are related at $D(R)$, the product of $R$ on states and the induced function relation on reads.

Fix $\underline Z$ and $k$. Reflexivity and identity extension make $\mathsf{force}\,k$ related to itself at $\forall X.\,D(X)\to\underline Z$. Instantiate its two sides at $\mathsf{Bool}$ and $\mathsf{Bool}\times\mathsf{Bool}$, choosing $R$. Applying the resulting relation to $d_P,d_Q$ gives equal computations at $\underline Z$. Congruence under $\lambda k$ and $\Lambda\underline Z$ yields $\vdash_{\rm PL}P=_E Q$. [Source derivation](Abstraction/Conservativity/Example.v.in)

</details>

**Apply transfer.** The wrapped translations of $P$ and $Q$ are contextually equivalent at $\widehat E$. For example, a native client may unpack the fields, allocate a case at the hidden type, seal the state, recover it, and pass it to the supplied read operation. The theorem covers every well-typed FPL client. Its conclusion is observational. Constructing an internal FPL derivation of the wrapped equality remains open. [Wrapped example](Abstraction/Conservativity/Example.v.in) · [Transfer theorem](Abstraction/Conservativity/Transfer.v.in)


### Check the proof yourself

From the repository root, run the following with Rocq, Iris and Autosubst installed.

~~~sh
JOBS=4 python3 src/Revive/FreshParam/Codex/Abstraction/Conservativity/check.py --kernel-check
~~~

The defaults check `Transfer.ground_characterization`, `Transfer.literal`, `Transfer.wrapped`, the value corollaries, and the package example. To check the fixed Boolean word from §5, append `Revive/FreshParam/Codex/Abstraction/Conservativity/SealTest.vo` to the command. The HTML stepper illustrates that word. Its universal claim for the two Boolean inputs is `SealTest.both_answers`. [Theorems](Abstraction/Conservativity/Transfer.v.in) · [Boolean word](Abstraction/Conservativity/SealTest.v.in) · [Value corollaries](Abstraction/Conservativity/Values.v.in)
