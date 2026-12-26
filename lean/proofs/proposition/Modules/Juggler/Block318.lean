import Juggler.Descent

namespace Juggler.Block318

private theorem checked1 : oddBlock 11 2605057 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2607105 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2609153 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2611201 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2605057 ≤ i) (hi : i < 2613249) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2609153
  ·
    by_cases cut1_2 : i < 2607105
    ·
      exact oddBlockSound 11 2605057 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2607105 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2611201
    ·
      exact oddBlockSound 11 2609153 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2611201 checked4 i (by omega) (by omega)

end Juggler.Block318
