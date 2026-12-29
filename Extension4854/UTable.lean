module

public import Extension4854.UBatch00
public import Extension4854.UBatch01
public import Extension4854.UBatch02
public import Extension4854.UBatch03
public import Extension4854.UBatch04
public import Extension4854.UBatch05
public import Extension4854.UBatch06
public import Extension4854.UBatch07
public import Extension4854.UBatch08
public import Extension4854.UBatch09
public import Extension4854.UBatch10

@[expose] public section
namespace C13b.UCheck

set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

def planes4854 : List ExactPlane := (((section00 ++ section01) ++ (section02 ++ (section03 ++ section04))) ++ ((section05 ++ (section06 ++ section07)) ++ (section08 ++ (section09 ++ section10))))

theorem planes4854_ready : Ready planes4854 := (Ready.append (Ready.append (Ready.append section00_ready section01_ready) (Ready.append section02_ready (Ready.append section03_ready section04_ready))) (Ready.append (Ready.append section05_ready (Ready.append section06_ready section07_ready)) (Ready.append section08_ready (Ready.append section09_ready section10_ready))))

end C13b.UCheck
