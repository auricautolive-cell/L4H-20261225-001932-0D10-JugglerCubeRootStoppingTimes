import Juggler.Descent

namespace Juggler.Block443

private theorem checked1 : oddBlock 11 3629057 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3631105 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3633153 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3635201 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3629057 ≤ i) (hi : i < 3637249) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3633153
  ·
    by_cases cut1_2 : i < 3631105
    ·
      exact oddBlockSound 11 3629057 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3631105 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3635201
    ·
      exact oddBlockSound 11 3633153 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3635201 checked4 i (by omega) (by omega)

end Juggler.Block443
