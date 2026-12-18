# CwApprox — Lean 4 형식화: "An FPT 2-approximation algorithm for clique-width"

(영문 README는 `README.md`입니다.)

`Final/main.tex` 원고의 수학적 내용을 Lean 4 + Mathlib으로 형식화한 프로젝트입니다.

- Lean `v4.37.0`, Mathlib `44f637c4` (2026-12 master). `lean-toolchain`, `lake-manifest.json` 참고.
- 빌드: `lake exe cache get` 후 `lake build` (캐시 서버 접근이 막혀 있으면 필요한 Mathlib 부분을 소스에서 빌드하며 몇 시간 걸립니다). Mathlib이 준비된 뒤 이 프로젝트 자체의 빌드는 1분 정도입니다.
- `lakefile.toml`의 `allowNonModules = true`: Mathlib은 module system용으로 표시되어 있어서, 이 설정이 없으면 Lake가 non-module 파일의 import 경고를 import 경로마다 반복 기록합니다. 그러면 `.lake/build/.../*.trace` 로그가 모듈 사슬을 따라 두 배씩 커져(GB 단위) 빌드가 메모리 부족으로 멈춥니다.
- 공리 확인: `#print axioms`로 `CwApprox.normal_layout`, `CwApprox.moduleWidth_le_cliqueWidth_le`, `CwApprox.dp_correct`, `CwApprox.moduleWidth_le_iff_dp`, `CwApprox.run_spec`, `CwApprox.run_cliqueWidth`, `CwApprox.Config.dpTab_ncard_le`, `CwApprox.step_table_ncard_le`, `CwApprox.Config.dpTab_unfold`, `CwApprox.Config.total_work_le`, `CwApprox.stepWork_le`, `CwApprox.runWork_le`, `CwApprox.Config.merge_small`, `CwApprox.expr_of_layout_size`, `CwApprox.inEnc_entries`, `CwApprox.runL_spec`, `CwApprox.runL_cliqueWidth`, `CwApprox.runWorkL_le`를 보면 모두 `[propext, Classical.choice, Quot.sound]`입니다.
- 경고: 빌드 경고는 린터 경고 60개만 남아 있습니다. 52개는 "쓰지 않는 section 변수가 자동으로 포함됨"인데, `omit`로 빼면 그 변수에 의존하는 가정(`h : Hyp …` 등)이나 호출부의 인자 위치가 바뀌는 경우라 그대로 두었습니다. 나머지 8개는 `<;>`를 `;`로 바꾸라는 제안인데, 바꾸면 일부 분기에서 "No goals" 오류가 나서 그대로 두었습니다. 사라진 Mathlib 이름(`if_pos` → `ite_eq_left` 등)은 모두 새 이름으로 바꿨습니다.

## 현재 상태

프로젝트 전체에 `sorry`가 없습니다. **정리 1.3(`normal_layout`), 명제 2.1, 보조정리 6.1, 6.2, 명제 6.3의 정당성(Claim 6.4–6.7, DP 방정식, 수락 조건; `dp_correct`), 반복 압축으로 조립한 정리 1.2와 1.1의 정당성(`run_spec`, `run_cliqueWidth`), DP 상태 수 상한(각 노드의 표 ≤ 2^{10000ξ²}, 압축 단계에서는 2^{O(k¹⁰)}; `dpTab_ncard_le`, `step_table_ncard_le`), DP가 병합하는 조합 수의 상한(트리 전체 ≤ (2n−1)·2^{30000ξ²}, 정리 1.2의 전 과정 ≤ n²·2^{34·10¹²·k¹⁰}; `total_work_le`, `runWork_le`), 조합 하나를 병합할 때 보조 그래프 L이 사는 정점 집합의 크기(위치 ≤ 18p+3개, 접속 ≤ 144ξ개; `merge_small`), 원고식 입력 encoding의 구성과 그 크기(O(k²i)개 항목; `extEnc`, `inEnc_entries`), 명제 2.1이 만드는 식의 크기(≤ (2n−1)(k²+7k+1)개 연산; `expr_of_layout_size`), 그리고 원고 그대로의 알고리즘(입력 encoding을 직접 만들고, 수락하면 탐색이 찾은 레이아웃과 그 encoding으로 다음 단계를 진행; `runL_spec`, `runL_cliqueWidth`, `runWorkL_le`)이 모두 증명되어 있습니다.** 비용 모델이 없으므로 "시간" 자체가 아니라 그 시간을 이루는 양(조합 수, 그래프 크기, 항목 수, 연산 수)을 셉니다. (약 18,000줄)

| 원고 | Lean | 상태 |
|---|---|---|
| 정의(2절): out complexity, 레이아웃, 너비, module-width, cut rank, h_U(X), λ_U(X), compatibility | `Basic.lean` | 정의 |
| 보조정리 2.2 (s ≤ h ≤ 2^s) | `rank_le_card_rows`, `card_rows_le_two_pow_rank` | 증명 완료 |
| 보조정리 2.3 (kernel of restrictions) | `kerRes_sub_iff`, `kerRes_anti`, `kerRes_eq_of_finrank`, `kerRes_disjoint` | 증명 완료 |
| record 함수, 식 (1), f(V)=2s | `recF`, `recD`, `recF_superadd`, `recF_univ` | 증명 완료 |
| 보조정리 3.1 | `Rect.partA/partB`, `Rect.card_classes_A/B`, `Rect.d_mono_i/j`, `Rect.additive` | 증명 완료 |
| 따름정리 3.2 | `serialize` | 증명 완료 |
| 보조정리 3.3 | `aggregate` | 증명 완료 (t = F의 bottom 간선 수) |
| Claim 4.2, 보조정리 4.1 | `exists_basis_leaves`, `stage_one` | 증명 완료 (상수 h₀ = 14r+6+k(10r+4)) |
| 따름정리 4.2 | `all_minima` | 증명 완료 |
| Claim 5.2 | `Claim52.valid_A/valid_B/mono/single_side/card_moves`, 구간 적용 `Iv.Hyp.new_width` | 증명 완료 |
| 보조정리 5.1 (한 경로) | `PR.path_reorder` | 증명 완료 |
| 보조정리 5.1, 5.2 (모든 경로) + 정리 1.3 증명의 factor 개수 | `shuffle_step` | 증명 완료 |
| 정리 1.3 | `normal_layout` | 증명 완료 |
| p(k,r) = O((r+1)k³) | `pBound_le` (k ≥ 1이면 p ≤ 2794(r+1)k³) | 증명 완료 |
| 명제 2.1 (mw ≤ cw ≤ 2·mw) | `layout_of_expr`, `expr_of_layout`, `moduleWidth_le_cliqueWidth_le` | 증명 완료 |
| 보조정리 6.1 (λ ≤ p ⇔ 혼잡도 ≤ p인 배치, fiber ≤ 3p+1) | `routing_iff`, `exists_placement`, `sepCost_le_of_placement`, `fiber_le` | 증명 완료 |
| 보조정리 6.2 (width ≤ w ⇔ w개 라벨의 class encoding) | `width_le_iff_classEnc` | 증명 완료 |
| Claim 6.5 (Q_e(R)의 경로 ⇔ 인접값) | `RTree.Q_path_iff` (부모 유일, 깊이 함수가 있는 일반 트리) | 증명 완료 |
| Claim 6.6 (비교 그래프) | `compare_bad_iff`, `compare_good_iff`, `Good.noBadWalk_iff` | 증명 완료 |
| Claim 6.4 ⇒ (국소 선택이 나타내는 레이아웃, 혼잡도 ≤ p, 너비 ≤ b) | `Good.layout`, `Good.congestion_le`, `Good.sepCost_le`, `Good.classEnc`, `Good.width_le` | 증명 완료 |
| Claim 6.4 ⇐ (λ ≤ p인 레이아웃을 나타내는 국소 선택, 주어진 encoding 실현) | `buildCfg`, `BuildHyp.valid`, `BuildHyp.good`, `BuildHyp.clusters_eq`, `BuildHyp.definesG`, `exists_config` | 증명 완료 |
| 명제 6.3의 특성화 (해 존재 ⇔ 연결·유일 루트·나쁜 닫힌 보행 없는 일관된 국소 선택) | `search_iff` | 증명 완료 |
| Claim 6.7 (병합: 경계 도달 관계, 나쁜 닫힌 보행 검출, 성분 수) | `MGraph.split_walk_iff`, `split_bad_iff`, `split_comps`, `treeSplit`, `cmp_congr`, `MergeHyp.harc_kid`, `cmp_t`, `cmp_kid` | 증명 완료 |
| DP 상태·병합 함수·병합 검사·수락 조건 | `St`, `stateOf`, `merge`, `MergeOK`, `Real`, `Step`, `Accept` (`DP.lean`) | 정의 |
| Claim 6.7 (병합된 상태 = 부분트리의 상태: 𝒫_t, 성분 수, 루트 수, Reach, 나쁜 닫힌 보행) | `MergeHyp.part_eq`, `comps_eq`, `roots_eq`, `reach_eq`, `bad_iff`, `merge_eq` | 증명 완료 |
| 명제 6.3의 DP 방정식 (t의 실현 상태 = 국소 선택과 자식의 실현 상태를 병합한 것) | `dp_step`, `step_leaf`, `dpTab`, `dpTab_eq` | 증명 완료 |
| 명제 6.3의 수락 조건 (루트 표의 수락 상태 ⇔ 좋은 국소 선택) | `dp_accept` | 증명 완료 |
| 명제 6.3 (정당성: 해 존재 ⇔ 루트 표에 수락 상태) | `dp_correct` | 증명 완료 |
| 정리 1.3 + 명제 6.3: 주어진 레이아웃 T로 mw(G) ≤ k 판정 | `moduleWidth_le_iff_dp` | 증명 완료 |
| module-width는 유도 부분그래프에서 늘지 않음 | `mwOn_mono`, `mwOn_le_iff` | 증명 완료 |
| 정리 1.2의 압축 단계 (입력 레이아웃 너비 ≤ 2k, cut rank ≤ 2k, DP 수락 ⇔ mw(G[S∪{v}]) ≤ k) | `inputH_width`, `cutRank_le_outCompl`, `compression_step`, `stepAccepts_iff` | 증명 완료 |
| 깨끗한 국소 선택 (유효 위치 밖에 자료 없음; 깨끗하게 만들어도 H와 비교 그래프는 그대로) | `Clean`, `cleanCfg`, `cleanCfg_good`, `cleanCfg_cmp` | 증명 완료 |
| 명제 6.3의 상태 수 (실현 가능 상태는 유한한 부호로 결정되고, 각 노드에 ≤ 2^{10000ξ²}개, ξ = (p+1)(w+b+1)) | `code_injOn`, `card_code_le`, `real_ncard_le`, `dpTab_ncard_le` | 증명 완료 |
| 정리 1.2 압축 단계의 표 크기 (각 표 ≤ 2^{12·10¹²·k¹⁰}) | `step_table_ncard_le` | 증명 완료 |
| 명제 6.3에서 노드 t가 병합하는 조합 (t의 국소 선택 × 두 자식 표의 항목; t의 표 = 이 조합들 중 `MergeOK`를 통과한 것의 병합) | `LocalChoices`, `work`, `dpTab_unfold` | 증명 완료 |
| 명제 6.3의 작업량 (국소 선택 ≤ 2^{10000ξ²}개, 노드마다 조합 ≤ 2^{30000ξ²}개, 노드 2n−1개 전체에서 ≤ (2n−1)·2^{30000ξ²}개) | `localChoices_ncard_le`, `work_le`, `IsHier.card_add_one`, `total_work_le` | 증명 완료 |
| 정리 1.2 (반복 압축이 성공 ⇔ mw(G) ≤ k, 성공하면 너비 ≤ k인 G의 레이아웃) | `run`, `run_spec` | 정당성 증명 완료 |
| 정리 1.2의 작업량 (S가 i개 정점일 때 한 단계 ≤ (2i+1)·2^{34·10¹²·k¹⁰}개 조합, 전 과정 ≤ n²·2^{34·10¹²·k¹⁰}개) | `stepWork`, `stepWork_le`, `runWork`, `runWork_le` | 증명 완료 (조합 수 기준) |
| 정리 1.1 (실패하면 cw(G) > k, 성공하면 라벨 2k개 이하, 연산 (2n−1)(k²+7k+1)개 이하의 clique-expression) | `run_cliqueWidth` | 증명 완료 |
| Claim 6.7의 비용 (일관성 검사를 통과한 조합마다 보조 그래프 L의 호는 표지 없는 고리이거나 위치 ≤ 18p+3개, 접속 ≤ 144ξ개의 집합 안에 있음; 그 집합에서 출발한 보행은 그 안에 머묾) | `vertsH`, `vertsQ`, `mergeH_arc`, `mergeQ_arc`, `merge_small`, `MGraph.walk_iff_restrict`, `MGraph.walk_stay` | 증명 완료 |
| 명제 2.1의 식 크기 (노드마다 합집합 1, 라벨 이동 k, η ≤ k², 클래스 합치기 ≤ 6k: 식 전체 ≤ (2n−1)(k²+7k+1)개 연산) | `CExpr.size`, `shiftE_size`, `joinAll_size`, `merge_exists`, `expr_of_layout_size` | 증명 완료 |
| 정리 1.2 증명의 입력 encoding (옛 라벨 a에 인접 비트 ε를 붙인 (a, ε), 새 루트는 ε를 읽음; 2k 라벨 class encoding이 됨; 항목 수 (2i+1)(4k+4k²)+(i+1) ≤ 9(i+1)(k+1)²) | `extEnc`, `inEnc`, `inLeft_spec`, `encEntries`, `inEnc_entries` | 증명 완료 |
| 정리 1.2, 1.1 (원고의 알고리즘: 상태 = 레이아웃 + 자식 순서 + k 라벨 encoding, 입력 encoding을 직접 구성, 수락하면 DP가 찾은 좋은 선택이 나타내는 레이아웃과 그 encoding으로 진행) | `LEnc`, `LEnc.next`, `runL`, `runL_spec`, `runL_cliqueWidth` | 증명 완료 |
| 정리 1.2의 작업량 (원고의 알고리즘, 전 과정 ≤ n²·2^{34·10¹²·k¹⁰}개 조합) | `runWorkL`, `runWorkL_le` | 증명 완료 (조합 수 기준) |
| class encoding을 바닥 집합 S ⊆ V와 정점 타입 {x // x ∈ S} 사이에서 옮김 | `ClassEnc.toSub`, `ClassEnc.ofSub`, `OrderedChildren.toSub`, `OrderedChildren.ofSub` | 증명 완료 |

실행시간은 그 시간을 이루는 양을 세어 형식화했습니다. Lean/Mathlib에는 표준 계산 비용 모델이 없으므로 "단계 수"를 직접 말할 수 없습니다. 원고의 분석은 (1) 노드마다 열거하는 조합의 수 2^{O(ξ²)}, (2) 조합 하나를 처리하는 시간 poly(ξ)(Claim 6.7: |B|, |Z| = O(ξ)이므로 L의 추이적 폐포가 O(ξ³)), (3) 노드 수 2n−1, (4) 단계마다 입력 encoding을 만드는 시간 O(k²i), (5) 명제 2.1의 변환 O(k²n²)로 이루어지는데, 각각을 다음처럼 형식화했습니다.

- (1), (3): 노드 t의 표는 정확히 (t의 국소 선택, 자식 표의 항목) 조합들 중 병합 검사를 통과한 것의 병합입니다(`dpTab_unfold`). 표는 2^{10000ξ²}개 이하의 상태만 담고(`dpTab_ncard_le`), 국소 선택도 2^{10000ξ²}개 이하이므로(`localChoices_ncard_le`) 노드마다 조합은 2^{30000ξ²}개 이하이고(`work_le`), 2n−1개 노드 전체에서 (2n−1)·2^{30000ξ²}개 이하입니다(`total_work_le`). 압축 단계(b = k, w = 2k, p = p(k, 2k))에서는 ξ ≤ 33532k⁵이므로 |S| = i인 단계의 조합은 (2i+1)·2^{34·10¹²·k¹⁰}개 이하이고(`stepWork_le`, `step_work_le`), 전 과정에서는 n²·2^{34·10¹²·k¹⁰}개 이하입니다(`runWork_le`, `runWorkL_le`).
- (2): 자식 간선의 일관성 검사를 통과한 조합마다, 병합의 보조 그래프 L(`mergeH`, `mergeQ`)의 호는 표지 없는 고리이거나 위치 18p+3개 이하의 집합 `vertsH`, 접속 144ξ개 이하의 집합 `vertsQ` 안에 있습니다(`merge_small`). 그 집합에서 출발한 보행은 그 안의 보행이고(`walk_iff_restrict`), 밖에서 출발한 보행은 자명합니다(`walk_stay`). 따라서 병합이 쓰는 𝒫_t, Reach_{t,j}, 표지 하나인 닫힌 보행은 모두 O(ξ)개 정점 위의 추이적 폐포입니다. 폐포 계산이 O(ξ³)라는 것 자체는 형식화하지 않았습니다.
- (4): 입력 encoding을 원고대로 직접 구성합니다(`extEnc`, `inEnc`). 항목 수는 (2i+1)(4k+4k²)+(i+1) ≤ 9(i+1)(k+1)²입니다(`inEnc_entries`). 원고의 알고리즘 `runL`은 이 encoding을 쓰고, 수락하면 DP가 찾은 좋은 선택이 나타내는 레이아웃과 그 k 라벨 encoding(`Good.classEnc`)으로 다음 단계를 진행합니다(`LEnc.next`). 정당성은 `runL_spec`, `runL_cliqueWidth`입니다.
- (5): 명제 2.1의 구성이 만드는 식은 노드마다 합집합 1개, 라벨 이동 k개, η 연산 k²개 이하, 클래스 합치기 6k개 이하로 전체 (2n−1)(k²+7k+1)개 이하의 연산을 가집니다(`expr_of_layout_size`). 인접 행을 비교하는 O(n) 시간은 형식화하지 않았습니다.

형식화하지 않은 것은 위에서 말한 원시 연산들의 시간(폐포 O(ξ³), 행 비교 O(n), 표 항목 하나를 채우는 O(1))과 상수 인자입니다.

Lean의 상태 `St`는 관계를 `Prop` 값 함수로 담고 표 `dpTab`은 `Set`이지만, 실현 가능한 상태는 유한한 부호(`code`)로 결정됩니다. 명제 6.3에서는 정당성을 형식화합니다: 해의 존재와 국소 조건을 만족하는 포트 그래프의 존재가 동치이고(`search_iff`), 그 조건을 트리를 따라 경계 자료만으로 검사할 수 있으며(Claim 6.7, `merge_eq`, `bad_iff`), 아래에서부터 계산한 표에 수락 상태가 있다는 것이 해의 존재와 동치입니다(`dp_step`, `dp_accept`, `dp_correct`). n = 1인 경우는 원고처럼 따로 둡니다(`search_iff`, `dp_correct`는 n ≥ 2, b ≥ 1을 가정합니다).

## 형식화 선택 (원고와 대조할 때 볼 부분)

1. **레이아웃 = 클러스터 족.** rooted full binary tree의 노드는 클러스터로 결정되므로, 레이아웃을 `IsHier univ H`로 표현합니다. 조건은 V와 모든 단원소를 포함하고, 원소가 공집합이 아니며, laminar이고, 단원소가 아닌 원소가 두 원소의 서로소 합이라는 것입니다(`Basic.lean`). 간선은 루트가 아닌 클러스터(부모로 가는 간선)로 나타냅니다.
2. **minimal mixed node.** "두 자식이 단색인 mixed 노드" 대신 "모든 진부분 클러스터가 단색인 mixed 클러스터"로 정의했습니다. 계층에서는 동치입니다.
3. **separation cost λ_U(X).** "U−D의 어느 성분도 X의 잎과 X 밖의 잎을 함께 갖지 않는다"를 "x∈X, y∉X마다 x–y 트리 경로 위에 D의 간선이 있다"로 정의했습니다. 간선 c가 x–y 경로 위에 있을 필요충분조건은 c가 둘 중 정확히 하나를 포함하는 것입니다(`Separates`, `sepCost`).
4. **cut rank.** `cutMatrix G A : Matrix {a // a ∈ A} {b // b ∉ A} (ZMod 2)`의 `Matrix.rank`입니다.
5. **f(S).** K_C(S)를 (V → 𝔽₂)의 부분공간으로 두었습니다. 즉 C 쪽 odd neighborhood 벡터들의 span과 "S 밖에서 0"인 벡터 공간의 교집합입니다(`Kspace`).
6. **마킹(4.1).** LCA 폐포를 "루트 + Z와 만나고 자기 Z-원소를 담는 최소 클러스터"로 정의했습니다(`IsMarked`). 증명은 원고의 bottom-up 재구성을 클러스터에 대한 귀납으로 따릅니다(`rebuild`).
7. **블록 셔플(5절) = 키에 의한 안정 정렬.** 경로의 측면 부분트리를 위치 0, 1, …로 번호 매기고, 블록(같은 쪽의 극대 연속 구간)마다 키를 줍니다. 유지되는 블록 β의 키는 M·β, 유지되는 블록 p 다음 구간에 속한 블록의 키는 M·p + mv(Claim 5.2의 move 번호)입니다(`PR.key`, M = 2·블록 수 + 4). 새 순서는 이 키로 위치를 안정 정렬한 것입니다(`sortK`, `PR.ord`). 구간마다 Claim 5.2는 보조정리 3.1의 사각형(`Iv.As`, `Iv.Bs`)으로 적용됩니다(`Interval.lean`).
8. **경로별 블록 수.** 한 경로의 새 순서는 한쪽 면으로만 이루어진 그룹 (4k+3)·(record 변화 수 + 2)개 이하로 나뉩니다(`PR.path_reorder`의 마지막 성분). 원고의 (4k+3)(b* + t) 합산보다 약간 강하고, 최종 상수는 원고의 c_{5.1}(k,r,2h)를 그대로 씁니다.
9. **모든 경로에 적용.** 원고는 경로를 하나씩 셔플합니다. 여기서는 클러스터에 대한 귀납으로 아래에서부터 트리를 다시 짓습니다. 경로 노드 L에서는 L에서 아래로 이어지는 경로 전체를 재배열합니다(`case_path`). 그 밖의 mixed 클러스터에서는 두 자식의 새 트리를 합칩니다(`case_join`). 각 단계에서 지키는 불변식은 `Inv`(계층, 너비, 한쪽 면 C에 대한 h 개수, 한쪽 면 factor 보존, factor 덮개 개수)와 `BInv`(경로 bottom 개수 ≤ 2h−1)입니다.

10. **clique-expression(명제 2.1).** `CExpr`는 i(v), ⊕, η_{i,j}, ρ_{i→j}의 귀납형이고, 라벨은 자연수입니다. k-expression은 쓰는 라벨이 모두 k 미만인 식입니다(`CExpr.Bounded k`, 원고의 [k] 대신 0,…,k−1). ⊕의 두 피연산자가 서로소이고 η_{i,j}에서 i ≠ j라는 조건은 `CExpr.Valid`입니다. `cliqueWidth G`는 G를 정의하는 식이 있는 최소 k입니다. 2k-expression을 만드는 쪽(`expr_of_layout`)은 원고처럼 두 번째 자식을 k만큼 옮기고(`shiftE`), 대표 쌍의 인접 여부로 η를 넣고(`joinAll`), 같은 S-외부 이웃 클래스의 라벨을 합친 뒤 k 이상인 라벨을 빈 라벨로 옮깁니다(`merge_exists`).
11. **배치와 혼잡도(보조정리 6.1).** 배치는 U의 클러스터를 T의 클러스터로 보내고 잎을 고정하는 함수입니다(`IsPlacement`). U의 간선 (u, par u)의 경로가 T에서 t 위의 간선을 지나는 것은 두 끝 중 정확히 하나가 t의 부분트리(⊆ t)에 놓일 때이므로, 혼잡도를 이 개수로 정의했습니다(`congestion`). 증명은 원고대로 δ의 submodularity와 posimodularity(`cut_submod`, `cut_posimod`), 포함 최소 minimizer `SX`의 단조성과 서로소성, λ' = λ_U(`lam_le_sepCost`, `sepCost_le_cut`)를 거칩니다. fiber 상한은 차수 대신 "가장 낮은 노드를 하나씩 지우는" 귀납으로 |Z| ≤ δ(Z) + 1을 보입니다(`card_le_cut_add_one`).
12. **class encoding(보조정리 6.2).** 자식 순서는 각 내부 클러스터의 왼쪽 자식을 고르는 함수 `left`로 줍니다. encoding은 모든 클러스터에서의 라벨을 자료로 갖고 ℓ_t(x) = φ_{t,i}(ℓ_{t_i}(x))를 조건으로 요구합니다(`ClassEnc.cons`). 라벨은 잎의 라벨과 φ로 결정되므로 원고의 재귀적 정의와 같은 개념입니다. 부호화된 그래프가 G라는 조건은 "모든 내부 클러스터 t에서 M_t가 왼쪽·오른쪽 자식 사이의 인접을 준다"로 적었습니다. 두 정점은 정확히 하나의 t(LCA)에서만 갈라지므로 원고의 정의와 같습니다.

13. **포트 그래프(명제 6.3).** 위치는 `Pos.tgt t i`(t의 target 위치), `Pos.lo t i`(= P^i_{t,par t}), `Pos.up t i`(= P^i_{par t,t}, 호스트는 par t)입니다. 설정 `Config`는 모든 노드의 국소 선택을 모은 것으로, 활성 위치, 국소 호, 포트 쌍 호의 방향(`out`: 그 포트에서 나감), 이진 target의 좌우 순서, 사상, 인접표, 잎 라벨로 이루어집니다. 포트 쌍 호는 양 끝에서 각각 읽습니다(`outN`, `inN`). 일관성(`ConsEdge`)이 있으면 두 읽기가 같습니다. 국소 조건은 `LocOK`, 전체 조건은 `Valid`입니다. 포트를 억제한 레이아웃은 target 위치 아래 잎들의 집합 족으로 정의합니다(`cl`, `clusters`).
14. **Q_e와 비교 그래프.** 일반 트리(`RTree`: 부모 유일, 깊이가 호마다 1 증가)와 encoding(`Enc`: 잎 라벨, 사상, 좌우 순서, 인접표; 포트에서는 항등 사상)에서 `Qarc`로 정의했습니다. 정점 (a, o, i, d)는 a에서의 결합 (a, o), 라벨 i, 방향 d(↑ = true)입니다. marked arc가 정확히 하나인 보행은 층이 0, 1인 그래프의 보행으로 나타냅니다(`MGraph.walk`).
15. **DP 상태.** 원고의 상태 성분을 그대로 둡니다: t의 국소 선택, 𝒫_t(관계로 저장, 비활성 위치는 단원소), W_t와 만나지 않는 H_t 성분 수와 루트 수(2에서 자름), 각 비교 그래프의 Reach_{t,0}, Reach_{t,1}. 병합 함수는 자식 상태와 국소 선택만으로 보조 그래프 L을 만들어 계산합니다(`merge`, `mergeQ`, `mergeH`, `mergeZ`). 자식 부분 그래프가 같다는 것에는 자식 간선의 일관성이 필요합니다(`MergeHyp.harc_kid`).
16. **DP 표와 수락 조건.** 부분트리의 상태는 전체 선택을 그 부분트리로 제한한 것(`sel`)에서 계산합니다(`stateOf`). `Real t`는 t의 부분트리에서 국소 조건, 아래 간선들의 일관성, 부분 비교 그래프에 marked arc가 정확히 하나인 닫힌 보행이 없음을 만족하는 선택들의 상태 집합입니다. `Step t R`은 t의 국소 선택 c와 자식 상태 σs ∈ R 중 `MergeOK`(자식 간선의 일관성, L에 나쁜 닫힌 보행 없음)를 통과한 조합의 `merge t c σs`를 모은 것이고, `dpTab`은 이것을 |t|에 대한 재귀로 아래에서부터 계산합니다. `dp_step`의 ⊇ 방향은 두 자식의 실현과 c를 접합하며, 상태가 부분트리 안의 선택에만 의존한다는 것(`stateOf_congr`)을 씁니다. 수락 조건 `Accept`는 원고대로 루트가 정확히 하나이고 H가 연결이라는 조건입니다: 루트 노드에 활성 위치가 있으면 W와 만나지 않는 성분이 없고 그 위치들이 한 성분에 있으며, 없으면 성분이 정확히 하나입니다.
17. **반복 압축(정리 1.1, 1.2).** 유도 부분그래프 G[S]는 정점 타입 `{x // x ∈ S}` 위의 그래프 `indG G S`입니다. 중간 레이아웃은 V 안의 바닥 집합 S 위의 계층(`IsHier S H`)으로 두고, 너비는 G[S]에서 잽니다(`outComplOn`, `widthOn`). 두 표현은 `IsHier.toSub`, `IsHier.ofSub`, `outCompl_indG`로 오갑니다. 정점 순서는 중복 없이 모든 정점을 담은 리스트 `vs`입니다. 각 단계는 원고대로 옛 루트와 새 잎을 새 루트의 두 자식으로 둡니다(`IsHier.join`, `inputH`). 각 단계는 입력 레이아웃의 자식 순서 하나(`stepOrder`)와 라벨 2k개짜리 class encoding 하나(`stepEnc`)를 고정하고(`Classical.epsilon`, `Nonempty.some`), 단계의 수락(`StepAccepts`)은 "그 encoding으로 DP(b = k, p = p(k, 2k))의 루트 표에 수락 상태가 있다"입니다. 원고는 encoding을 직접 구성하는데, `compression_step`에 따르면 답은 이 선택과 무관합니다. 선택을 고정해 두었으므로 단계의 작업량(`stepWork`)이 하나로 정해집니다. 수락된 단계 다음에는 G[S ∪ {v}]의 너비 ≤ k인 레이아웃을 하나 고릅니다(`Classical.epsilon`). 정당성은 어느 레이아웃을 고르든 성립합니다. 원고 그대로의 알고리즘은 `runL`(`Paper.lean`, 선택 20)입니다.

18. **상태 수.** 상태가 유한한 자료로 결정되려면 국소 선택이 유효하지 않은 위치에 자료를 갖지 않아야 합니다. 그래서 DP는 깨끗한 선택(`Clean`)만 씁니다(`SubOK.clean`, `Step`의 조건). `dp_accept`의 ← 방향에서는 `search_iff`가 준 선택을 깨끗하게 만듭니다(`cleanCfg`; H와 비교 그래프가 그대로임을 `cleanCfg_good`, `cleanCfg_cmp`로 보입니다). 부호 `code`는 원고의 비트 표현에 해당합니다: t의 유효 위치(`posAt`, 6p+1개 이하)에서의 국소 선택, 그 위의 𝒫_t, 두 개수, 그리고 t가 운반하는 접속(`Idx`: T 쪽은 세 이웃 × [w] × 방향, H 쪽은 위치 × 네 칸(짝, 국소 진입 이웃, 왼쪽·오른쪽 국소 진출 이웃) × [b] × 방향) 위의 Reach_{t,j}입니다. 다른 위치는 비활성이고, 다른 정점은 비교 그래프의 어떤 호에도 없으므로(`cmp_rel`) 그 위에서 𝒫_t와 Reach는 자명합니다(`part_rule`, `reach_rule`). 원고는 국소 위상을 차수 ≤ 3을 이용해 O((p+1)log(p+2)) 비트로 세는데, 여기서는 위치 쌍 전체의 관계와 사상으로 세어 더 거칠지만 같은 O(ξ²)를 얻고, 상수 10000을 명시합니다.

19. **작업량.** 노드 t에서의 조합은 t의 국소 선택 c(`LocalChoices`: `Step`의 c와 같은 조건, 즉 t에 지지되고 깨끗하며 t의 국소 조건을 만족)와, t가 내부 노드이면 두 자식 표의 항목 하나씩입니다. `work t` = |국소 선택| × |왼쪽 자식 표| × |오른쪽 자식 표|입니다(잎에서는 |국소 선택|). 국소 선택은 t의 유효 위치에서의 자료로 결정되므로(`locCode_injOn`, `eq_of_posAt`) 상태와 같은 방식으로 셉니다. 노드 수는 full binary tree의 2|S|−1입니다(`IsHier.card_add_one`). `runWork`는 `run`과 같은 재귀(같은 `StepAccepts`, 같은 `Classical.epsilon` 레이아웃)로 각 단계의 `stepWork`를 더한 것이고, |S| = i인 단계의 입력 레이아웃은 2i+1개 노드를 가지므로(`card_inputH_le`) Σᵢ(2i+1) = n²−1에서 n²·2^{34·10¹²·k¹⁰}이 나옵니다(`runFromWork_le`의 불변식).

20. **원고의 알고리즘(`Paper.lean`).** 상태 `LEnc`는 바닥 집합 S, G[S]의 레이아웃 H(너비 ≤ k), 자식 순서, k 라벨 class encoding입니다. class encoding은 V 위의 G와 S 위의 계층으로 적습니다(`ClassEnc G H left k`; 조건이 H의 클러스터에만 걸리므로 G[S]의 encoding과 같은 뜻). DP는 정점 타입 {x // x ∈ S ∪ {v}} 위에서 돌므로 encoding을 `ClassEnc.toSub`, `ClassEnc.ofSub`로 옮깁니다. 입력 encoding `extEnc`의 라벨 (a, ε)는 Fin (2k)의 a + kε로 적습니다(`pairLab`, `labFst`, `labSnd`). 새 루트의 왼쪽 자식은 옛 루트입니다(`joinLeft`). 수락하면 `dp_accept`가 준 좋은 선택 중 하나를 `Classical.choose`로 골라(원고의 역추적에 해당) 그 레이아웃 `Good.clusters`와 encoding `Good.classEnc`를 다음 상태로 씁니다.
21. **병합의 정점 집합.** `vertsH`는 t와 두 자식의 유효 위치, `vertsQ`는 t의 국소 선택과 두 자식 상태의 국소 선택으로 해독한 접속(`dec`)입니다. 증명은 일관성 검사를 통과한 조합을 `dp_step`과 같은 방식으로 접합해(`exists_glued`) 병합 가정(`MergeHyp`)을 얻고, 분할 정리의 호 조건(`SplitHyp.arc`)과 `harc_act`, `mem_range_dec`를 씁니다. 자식 Reach에서 오는 고리(자명한 보행)는 B 밖의 정점에도 있으므로 "표지 없는 고리이거나 B 안의 호"로 진술합니다.

## 파일

- `Basic.lean` 정의와 상수 (`recordBound`, `h0`, `blockBound`, `pBound`)
- `Hier.lean` 계층 API: 부분트리, join, restriction, substitution, h 개수의 변화
- `Records.lean` 2.2, 2.3절, record 함수, 보조정리 3.1, 따름정리 3.2
- `Aggregate.lean` 보조정리 3.3
- `StageOne.lean` 4절 (보조정리 4.1, 따름정리 4.2)
- `Minima.lean`, `Claim52.lean` Claim 5.2의 조합적 핵심
- `Chain.lean` 경로(측면 부분트리 사슬) 트리 구성과 그 h 개수
- `SortK.lean` 자연수 키에 의한 안정 정렬과 그 성질
- `Interval.lean` 한 구간에 Claim 5.2와 보조정리 3.1을 적용
- `PathReorder.lean` 블록, 유지 블록, 키, 한 경로의 보조정리 5.1 (`PR.path_reorder`)
- `Shuffle.lean` 모든 경로에 대한 재구성, 보조정리 5.1/5.2 (`shuffle_step`)
- `Normal.lean` 정리 1.3 조립, λ ≤ 2·(factor 수), p(k,r) 점근 상한
- `CliqueWidth.lean` clique-expression, clique-width, 명제 2.1과 식의 크기 `expr_of_layout_size`
- `ClassEnc.lean` class encoding, 보조정리 6.2
- `Routing.lean` 배치, 혼잡도, minimizer, 보조정리 6.1
- `Walks.lean` marked arc를 센 보행, Claim 6.7의 분할 정리 (`split_walk_iff`, `split_bad_iff`)
- `QGraph.lean` 일반 트리의 encoding, Q_e, Claim 6.5
- `Compare.lean` 비교 그래프, Claim 6.6
- `TreeT.lean` 입력 레이아웃과 그 class encoding을 일반 트리로
- `PortGraph.lean`, `PortTree.lean` 위치, 국소 선택, H, H가 트리임
- `PortLayout.lean` Claim 6.4 ⇒, 나타낸 레이아웃의 class encoding과 너비
- `PortBuild.lean` Claim 6.4 ⇐ (경로와 포트 번호로 국소 선택 구성)
- `Search.lean` 명제 6.3의 특성화 `search_iff`
- `Count.lean` 병합 시 성분 수 (`split_comps`)
- `Local.lean`, `DPBase.lean` 제한·접합(`sel`), 국소성, T를 따른 분할
- `DP.lean`, `DPMerge.lean` DP 상태, 병합, Claim 6.7 (병합의 정당성 `merge_eq`, `bad_iff`)
- `DPStep.lean` DP 방정식 `dp_step`, 수락 조건 `dp_accept`, 표 `dpTab`, 명제 6.3 `dp_correct`
- `Decide.lean` 정리 1.3과 명제 6.3의 결합 `moduleWidth_le_iff_dp`
- `Compress.lean` 유도 부분그래프, 반복 압축 `run`, 정리 1.2 `run_spec`, 정리 1.1 `run_cliqueWidth`
- `DPClean.lean` 깨끗한 국소 선택, `cleanCfg`와 그 불변성
- `DPCount.lean` 상태의 부호, 단사성, 상태 수 상한 `dpTab_ncard_le`, 압축 단계의 표 크기 `step_table_ncard_le`
- `Work.lean` DP가 병합하는 조합(`LocalChoices`, `work`, `dpTab_unfold`)과 그 수의 상한 `total_work_le`, 압축 단계와 전 과정의 작업량 `stepWork_le`, `runWork_le`
- `MergeCost.lean` Claim 6.7의 비용: 보조 그래프의 정점 집합 `vertsH`, `vertsQ`와 `merge_small`
- `MainResults.lean` 원고의 주요 정리를 가정까지 그대로 다시 적은 파일과 `#print axioms`
- `Paper.lean` class encoding 옮기기, 원고의 입력 encoding `extEnc`와 크기 `inEnc_entries`, 원고의 알고리즘 `runL`과 `runL_spec`, `runL_cliqueWidth`, `runWorkL_le`
