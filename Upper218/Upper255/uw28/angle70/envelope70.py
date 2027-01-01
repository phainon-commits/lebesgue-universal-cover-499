"""Support data for intersecting right-arc rows, in x=l/s coordinates."""

def intersections(pieces, end, require):
    result=[]
    for (height_left,slope_left),(height_right,slope_right) in zip(pieces,pieces[1:]):
        require(slope_left.l>slope_right.h,"right arc slopes must strictly decrease")
        x=(height_right-height_left)/(slope_left-slope_right)
        require(x.l>0 and x.h<end.l,"right arc intersection outside the angle window")
        require(not result or result[-1][0].h<x.l,"right arc intersections must be ordered")
        result.append((x,height_left,slope_left,height_right,slope_right))
    return result
