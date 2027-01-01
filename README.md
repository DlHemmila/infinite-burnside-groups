# Infinite free Burnside groups: odd exponents from 97, even exponents from 382

Take the free group on $m$ generators and set the $n$-th power of **every** element equal to 1. The result is the free Burnside group $B(m,n)$. In 1902 Burnside asked whether such a group is always finite. This repository contains a complete proof in Lean 4 that it is infinite in the following cases.

> **Theorem.** Let $m \ge 2$. The group $B(m,n)$ is infinite
>
> * for all **odd** $n \ge 97$,
> * for all **even** $n \ge 382$.

So it is infinite for every $n \ge 381$. Some smaller even exponents are covered as well. From 306 on, the only even numbers left open are $308, 316, 324, 332, 340, 348, 356, 364, 372$ and $380$.

Each statement has no hypotheses besides the ones written here. All proofs are checked by Lean's kernel. They use Lean's three standard axioms and Mathlib.

## What to read first

[`Burnside381/Statement.lean`](Burnside381/Statement.lean) says what is proved. It is one page, imports only Mathlib and uses nothing from the proof:

```lean
abbrev FreeBurnside (α : Type) (n : ℕ) : Type :=
  FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}

def OddFrom97 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 97 ≤ n → Odd n → Infinite (FreeBurnside (Fin m) n)

def EvenFrom382 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 382 ≤ n → Even n → Infinite (FreeBurnside (Fin m) n)
```

[`Burnside381/Check.lean`](Burnside381/Check.lean) proves these statements and prints the axioms. It also derives the theorem of Novikov and Adian for odd $n \ge 665$ in the form in which it is posed as a [formalization problem](https://lean-lang.org/eval/problems/novikov_adian_burnside_odd/).

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Git, about 10 GB of disk space and 8 GB of memory.

```sh
sh check.sh
```

The script downloads the compiled Mathlib, builds the project from source, compares the axioms of the main theorems with the expected list, and sends every module of the project through Lean's kernel a second time. The same script runs on GitHub after every change.

You do not have to trust the authors or the comments in the files. You have to trust the page with the statement, the definitions of free groups and quotients in Mathlib, and Lean's kernel.

## How the proof works

The [proof guide](PROOF.md) explains the ideas on a few pages. The full arguments are in

* [docs/odd.md](docs/odd.md): odd exponents from 97,
* [docs/long-runs.md](docs/long-runs.md): one long case of that proof,
* [docs/even.md](docs/even.md): multiples of 8 from 312, and the step to all even exponents from 382.

| Folder | Content |
| --- | --- |
| `Burnside381/Odd` | odd exponents from 97, 291 files, no Mathlib |
| `Burnside381/Even` | multiples of 8 from 312, 116 files |
| `Burnside381/Join.lean`, `Main.lean` | both parts together: odd from 97, even from 382 |

## Status

The mathematics and the Lean code were written by AI systems, Claude (Anthropic) and Codex (OpenAI), under human direction. **No expert outside this project has read the proof so far.** The kernel check guarantees that the statements follow from the axioms. It does not say how the proof relates to earlier work, and it does not replace a reader. Comments, questions and corrections are welcome as issues.

## Earlier and related work

That $B(m,n)$ is infinite for large odd $n$ is a theorem of Novikov and Adian (1968). For even exponents the first proofs are due to Ivanov and to Lysenok. [REFERENCES.md](REFERENCES.md) lists the sources we use and other recent results, several of them with Lean proofs.

## License

[Apache 2.0](LICENSE), the license of Lean and Mathlib.
