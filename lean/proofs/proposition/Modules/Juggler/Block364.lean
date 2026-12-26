import Juggler.Descent

namespace Juggler.Block364

private theorem checked1 : oddBlock 11 2981889 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2983937 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2985985 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2988033 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2981889 ≤ i) (hi : i < 2990081) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2985985
  ·
    by_cases cut1_2 : i < 2983937
    ·
      exact oddBlockSound 11 2981889 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2983937 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2988033
    ·
      exact oddBlockSound 11 2985985 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2988033 checked4 i (by omega) (by omega)

end Juggler.Block364
