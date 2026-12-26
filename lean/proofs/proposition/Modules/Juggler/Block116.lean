import Juggler.Descent

namespace Juggler.Block116

private theorem checked1 : oddBlock 11 950273 = true := by decide +kernel
private theorem checked2 : oddBlock 11 952321 = true := by decide +kernel
private theorem checked3 : oddBlock 11 954369 = true := by decide +kernel
private theorem checked4 : oddBlock 11 956417 = true := by decide +kernel

theorem covered (i : Nat) (lo : 950273 ≤ i) (hi : i < 958465) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 954369
  ·
    by_cases cut1_2 : i < 952321
    ·
      exact oddBlockSound 11 950273 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 952321 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 956417
    ·
      exact oddBlockSound 11 954369 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 956417 checked4 i (by omega) (by omega)

end Juggler.Block116
