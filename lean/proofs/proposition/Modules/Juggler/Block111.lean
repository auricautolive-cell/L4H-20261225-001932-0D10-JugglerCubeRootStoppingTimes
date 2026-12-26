import Juggler.Descent

namespace Juggler.Block111

private theorem checked1 : oddBlock 11 909313 = true := by decide +kernel
private theorem checked2 : oddBlock 11 911361 = true := by decide +kernel
private theorem checked3 : oddBlock 11 913409 = true := by decide +kernel
private theorem checked4 : oddBlock 11 915457 = true := by decide +kernel

theorem covered (i : Nat) (lo : 909313 ≤ i) (hi : i < 917505) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 913409
  ·
    by_cases cut1_2 : i < 911361
    ·
      exact oddBlockSound 11 909313 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 911361 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 915457
    ·
      exact oddBlockSound 11 913409 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 915457 checked4 i (by omega) (by omega)

end Juggler.Block111
