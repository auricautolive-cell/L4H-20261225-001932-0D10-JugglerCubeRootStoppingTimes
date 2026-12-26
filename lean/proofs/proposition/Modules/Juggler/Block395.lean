import Juggler.Descent

namespace Juggler.Block395

private theorem checked1 : oddBlock 11 3235841 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3237889 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3239937 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3241985 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3235841 ≤ i) (hi : i < 3244033) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3239937
  ·
    by_cases cut1_2 : i < 3237889
    ·
      exact oddBlockSound 11 3235841 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3237889 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3241985
    ·
      exact oddBlockSound 11 3239937 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3241985 checked4 i (by omega) (by omega)

end Juggler.Block395
