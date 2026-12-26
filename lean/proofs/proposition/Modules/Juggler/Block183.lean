import Juggler.Descent

namespace Juggler.Block183

private theorem checked1 : oddBlock 11 1499137 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1501185 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1503233 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1505281 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1499137 ≤ i) (hi : i < 1507329) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1503233
  ·
    by_cases cut1_2 : i < 1501185
    ·
      exact oddBlockSound 11 1499137 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1501185 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1505281
    ·
      exact oddBlockSound 11 1503233 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1505281 checked4 i (by omega) (by omega)

end Juggler.Block183
