import Juggler.Descent

namespace Juggler.Block112

private theorem checked1 : oddBlock 11 917505 = true := by decide +kernel
private theorem checked2 : oddBlock 11 919553 = true := by decide +kernel
private theorem checked3 : oddBlock 11 921601 = true := by decide +kernel
private theorem checked4 : oddBlock 11 923649 = true := by decide +kernel

theorem covered (i : Nat) (lo : 917505 ≤ i) (hi : i < 925697) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 921601
  ·
    by_cases cut1_2 : i < 919553
    ·
      exact oddBlockSound 11 917505 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 919553 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 923649
    ·
      exact oddBlockSound 11 921601 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 923649 checked4 i (by omega) (by omega)

end Juggler.Block112
