# 有向質量解釈 / Oriented Mass Interpretation

反物質を逆行する固有時と負の有向質量によって記述する，相対論的古典力学の幾何学的再定式化に関する論文 PDF および Lean 4 形式検証コードのリポジトリです。

本解釈は未知の相互作用や新現象を仮定するものではなく，すべての物理的観測量において標準的な特殊・一般相対性理論と数学的に同型な幾何学的再解釈です。Bondi 型負質量に特有の負エネルギー・反重力・暴走運動は生じません。

---

## 論文 / Paper

- **タイトル:** 有向質量解釈 --- 反物質を包含する相対論的古典力学の幾何学的再定式化 ---
- **著者:** ΓΑΛΑΞ
- **執筆・改訂:** 初稿 2024年7月末 -- 2025年1月末 / 改訂 2026年11月末
- **本文 PDF:** [`paper/oriented-mass-interpretation.pdf`](paper/oriented-mass-interpretation.pdf)

### 主な内容

1. **固有時空 $`\mathcal{E}^4`$ の幾何学:** 全周角 $`\tau = 2\pi`$ と有理化 Planck 単位系 $`c = \hbar = \varepsilon_0 = 2\tau G = k_B = 1`$ のもとで，すべての物理的実体の運動を3次元単位球面 $`S^3`$ 上の伝播ベクトルとして記述します。
2. **反物質を包含する $`(1+3)`$ 次元固有 Lorentz 群:** 向き荷 $`\varepsilon = \mathrm{sgn}(\cos \kappa)`$ を保持した変換 $`L(\kappa_L, \hat{\boldsymbol{v}}_L) \in SO(1,3)`$ を構成し，反静止系極限 $`\kappa_L = \tau/2`$ で方向非依存の時空全反転 $`-I_4`$ へ帰着させます。
3. **Gudermann 変換と等固有加速度運動:** 円角とラピディティの対応から光速障壁と反物質の正常な双曲線軌道を導出します。
4. **最小作用の原理と正定値エネルギー:** 自由粒子作用 $`S_{\mathrm{free}} = -\int m \thinspace \mathrm{d}s`$ における符号同時反転 $`m \thinspace \mathrm{d}s > 0`$ から，正定値エネルギー $`E = m \sec \kappa > 0`$，多粒子系の線形変換則，および単一光子対消滅の禁止を証明します。
5. **電磁気学と古典的 $`CPT`$ 対称性:** 有向電荷 $`q = \varepsilon q_0`$ により反物質の逆偏向と Maxwell 方程式の共変性を導き，反静止系変換 $`-I_4`$ が古典的 $`CPT`$ 変換として機能することを示します。
6. **曲がった時空での重力結合:** 共変向き荷 $`\varepsilon = \mathrm{sgn}(g_{\mu\nu} V^\mu u^\nu)`$ を導入し，Hilbert 変分による正定値エネルギー密度 $`T_{\mu\nu} V^\mu V^\nu > 0`$ と測地線不変性から反重力の非存在を論証します。
7. **有向保存荷と反応選択則:** すべての加法的保存荷へ共通の擬スカラー変換則を課し，同種対消滅の許容と異種消滅の禁止を導きます。

---

## リポジトリ構成 / Repository Structure

```text
oriented-mass-interpretation/
├── README.md
├── LICENSE
├── .gitignore
├── paper/
│   └── oriented-mass-interpretation.pdf   # 論文 PDF
└── lean/
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── lean-toolchain
    └── OrientedMassInterpretation.lean    # Lean 4 形式検証コード
```

---

## Lean 4 形式検証の再現手順 / Formal Verification

Lean 4 および `lake` がインストールされた環境で，以下のコマンドを実行して証明の検証を行えます。

```bash
cd lean
lake exe cache get
lake build
```

---

## Overview in English

This repository contains the paper PDF and Lean 4 formal verification code for the **Oriented Mass Interpretation**, an axiomatic geometric reformulation of classical relativistic mechanics incorporating antimatter.

- **Mathematical equivalence:** The framework is mathematically isomorphic to standard special and general relativity in all physical observables. No negative energy, antigravity, or Bondi-type runaway motion arises.
- **Core structure:** Under the circle constant $`\tau = 2\pi`$ and rationalized Planck units $`c = \hbar = \varepsilon_0 = 2\tau G = k_B = 1`$, all worldlines propagate at light speed on $`S^3`$ inside a 4D Euclidean proper spacetime $`\mathcal{E}^4`$. Coupling an orientation charge $`\varepsilon = \mathrm{sgn}(\cos \kappa) \in \lbrace +1, -1 \rbrace`$ to mass $`m = \varepsilon m_0`$ and additive conserved charges $`Q_I = \varepsilon Q_{I,0}`$ yields positive-definite free action $`m \thinspace \mathrm{d}s > 0`$, isotropic classical $`CPT`$ inversion $`L(\tau/2, \hat{\boldsymbol{v}}_L) = -I_4 \in SO(1,3)`$, covariant electromagnetism, positive gravitational source $`T_{\mu\nu} V^\mu V^\nu > 0`$ in curved spacetime, and annihilation selection rules.
- **Paper:** [`paper/oriented-mass-interpretation.pdf`](paper/oriented-mass-interpretation.pdf) (written in Japanese).
- **Formalization:** [`lean/OrientedMassInterpretation.lean`](lean/OrientedMassInterpretation.lean) verified without `sorry`.

---

## 作成経緯と AI の利用について / Note on Authorship

本論文の理論的骨格は，著者が高校2年時の2024年7月末から2025年1月末にかけて先行研究とは独立に執筆した初稿に基づきます。2026年11月末の改訂および Lean 4 による形式検証の整備にあたっては，大規模言語モデル Gemini との協働を行いました。詳細は論文末尾の「付記」に記載しています。

---

## ライセンス / License

本リポジトリは対象物ごとに以下の2種類のライセンスを適用します。詳細は [`LICENSE`](LICENSE) を参照してください。

- **Lean 4 コード (`lean/`):** MIT License
- **論文 PDF (`paper/`):** Creative Commons Attribution 4.0 International (CC BY 4.0)