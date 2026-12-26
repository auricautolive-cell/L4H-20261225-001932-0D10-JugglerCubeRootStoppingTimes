import Juggler.Descent

namespace Juggler.Block146

private theorem checked1 : oddBlock 11 1196033 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1198081 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1200129 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1202177 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1196033 ≤ i) (hi : i < 1204225) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1200129
  ·
    by_cases cut1_2 : i < 1198081
    ·
      exact oddBlockSound 11 1196033 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1198081 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1202177
    ·
      exact oddBlockSound 11 1200129 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1202177 checked4 i (by omega) (by omega)

end Juggler.Block146
