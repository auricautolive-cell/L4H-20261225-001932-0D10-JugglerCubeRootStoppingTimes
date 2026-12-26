import Juggler.Descent

namespace Juggler.Block133

private theorem checked1 : oddBlock 11 1089537 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1091585 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1093633 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1095681 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1089537 ≤ i) (hi : i < 1097729) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1093633
  ·
    by_cases cut1_2 : i < 1091585
    ·
      exact oddBlockSound 11 1089537 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1091585 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1095681
    ·
      exact oddBlockSound 11 1093633 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1095681 checked4 i (by omega) (by omega)

end Juggler.Block133
