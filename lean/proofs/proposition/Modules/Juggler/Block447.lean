import Juggler.Descent

namespace Juggler.Block447

private theorem checked1 : oddBlock 11 3661825 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3663873 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3665921 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3667969 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3661825 ≤ i) (hi : i < 3670017) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3665921
  ·
    by_cases cut1_2 : i < 3663873
    ·
      exact oddBlockSound 11 3661825 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3663873 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3667969
    ·
      exact oddBlockSound 11 3665921 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3667969 checked4 i (by omega) (by omega)

end Juggler.Block447
